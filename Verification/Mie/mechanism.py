"""Replay the contact calculation independently of the Lean/Julia density derivative."""
import csv
import hashlib
import json
import math
from pathlib import Path
import argparse
import mpmath as mp

HERE = Path(__file__).resolve().parent
REF = HERE / "reference"
mp.mp.dps = 70
M = mp.mpf
PARAM = {"n-butane": ("1.8514", "4.0887", "273.64", "13.65"),
         "ethanol": ("1.9600", "3.4914", "168.15", "7.6134")}


def calculate(name, T, c, d):
    m, sigma, epsilon, r = map(M, PARAM[name])
    a, x, u = M(6), sigma / d, epsilon / T
    C = r / (r-a) * (r/a)**(a/(r-a))
    z = mp.pi * c * M("6.02214076e-7") * m * d**3 / 6
    h = 1-z
    zb = z*x**3
    alpha = C*(1/(a-3)-1/(r-3))
    # Lafitte et al. (2013), Eqs. 46-50. Expanded polynomial, not Horner form.
    k0 = -mp.log(h)+(42*z-39*z**2+9*z**3-2*z**4)/(6*h**3)
    k1 = (z**4+6*z**2-12*z)/(2*h**3)
    k2 = -3*z**2/(8*h**2)
    k3 = (-z**4+3*z**2+3*z)/(6*h**3)
    L = k0 + k1*x + k2*x**2 + k3*x**3

    # Integrate the two radial moments directly (Eqs. 28-29).
    def moment(lam):
        i = mp.quad(lambda t: t**(2-lam), [1,x])
        j = mp.quad(lambda t: (t-1)*t**(2-lam), [1,x])
        coeff = (("0.81096","1.7888","-37.578","92.284"),
                 ("1.0205","-19.341","151.26","-463.50"),
                 ("-1.9057","22.845","-228.14","973.92"),
                 ("1.0885","-6.1962","106.98","-677.64"))
        b = [sum(M(t)/lam**k for k,t in enumerate(row)) for row in coeff]
        def term(y):
            e = sum(t*y**k for k,t in enumerate(b,1))
            S = -(1-e/2)/((lam-3)*(1-e)**3)
            B = ((1-y/2)*i - 9*y*(1+y)*j/2)/(1-y)**3
            return x**lam*(S+B)
        return term, x**lam*(i/2-9*j)
    (A,ba),(R,br),(AA,_),(AR,_),(RR,_) = map(moment,[a,r,2*a,a+r,2*r])
    K = lambda y: (1-y)**4/(1+4*y+4*y**2-4*y**3+y**4)
    # Differentiate the two perturbation terms numerically at high precision.
    g1 = C*(3*mp.diff(lambda y: y*(A(y)-R(y)),z) - a*A(z)+r*R(z))
    g2m = C**2*(M("1.5")*mp.diff(lambda y: y*K(y)*(AA(y)-2*AR(y)+RR(y)),z)
                - K(z)*(r*RR(z)-(a+r)*AR(z)+a*AA(z)))
    gamma = 10*(1-mp.tanh(10*(M("0.57")-alpha)))*zb*mp.expm1(u)*mp.exp(-M("6.7")*zb-8*zb**2)
    n1,n2 = u*g1,u**2*(1+gamma)*g2m
    N = n1+n2
    chain = (1-m)*(L+N*mp.exp(-L))
    pole = M(5)/6*(x-1)**2*(x+2)
    return dict(eta=z,x=x,log_g0=L,g0=mp.exp(L),first=n1,second=n2,N=N,
                base_chain=(1-m)*L,correction=(1-m)*N*mp.exp(-L),chain=chain,
                chain_pole=(1-m)*pole,dispersion_pole=12*m*u*C*(ba-br))

def read(path):
    with path.open(encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def write(path, rows):
    with path.open("w", encoding="utf-8", newline="") as stream:
        w = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def feos_points(path, points):
    import feos as f
    import si_units as si
    if hashlib.sha256(path.read_bytes()).hexdigest() != json.loads((REF/"julia.json").read_text())["db_sha256"]:
        raise ValueError("Parameter snapshot mismatch")
    out = []
    for point in points:
        name, T, c = point["fluid"], float(point["T"]), float(point["c"])
        record = f.PureRecord.from_json([name], str(path), f.IdentifierOption.Name)[0]
        eos = f.EquationOfState.saftvrmie(f.Parameters.new_pure(record))
        def state(rho):
            return f.State(eos, temperature=T*si.KELVIN, density=rho*si.MOL/si.METER**3)
        z = state(c)
        terms = dict(z.residual_molar_helmholtz_energy_contributions())
        dc = float(terms["Dispersion + Chain"]/(si.JOULE/si.MOL))/(T*8.31446261815324)
        out.append(dict(fluid=name, c=point["c"], feos_version=f.__version__,
                        dispersion_chain=dc,pressure_Pa=float(z.pressure()/si.PASCAL)))
    return out


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--db", type=Path, help="Regenerate FeOS with the original lafitte2013.json")
    ap.add_argument("--inputs", type=Path, default=REF)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    points = read(REF/"chain_points.csv")
    julia = read(args.inputs/"chain_engine.csv")
    clap = read(args.inputs/"chain_clapeyron.csv")
    feos = feos_points(args.db, points) if args.db else read(REF/"chain_feos.csv")
    if args.db:
        write(args.inputs/"chain_feos.csv", feos)
    check(len(julia) == len(points) == len(feos) == len(clap) == 12, "Need all states")
    frozen = {r["fluid"]: r for r in read(HERE/"stability.csv")
              if r["diameter_case"] == "recorded"}
    states = ["vapor","liquid","scan_cap","dense_trial","extra_root","upper_endpoint"]
    results = []
    for i, (p, j, k, b) in enumerate(zip(points, julia, clap, feos)):
        name = p["fluid"]
        old = frozen[name]
        trial, upper = ("22000","25424") if name == "n-butane" else ("35000","38800")
        densities = [old["vapor_mol_m3"], old["liquid_mol_m3"], old["cap_mol_m3"],
                     trial, old["extra_mol_m3"], upper]
        check((p["T"], p["d"], p["c"]) == (old["T_K"], old["d_A"], densities[i%6]),
              "Input differs from stability benchmark")
        check(all((q["fluid"],q["c"]) == (name,p["c"]) for q in [j,k,b]), name)
        r = calculate(name, M(p["T"]), M(p["c"]), M(p["d"]))
        for t in (j,k):
            check(abs(float(r["eta"])-float(t["eta"]))<1e-12, "Inconsistent packing")
        check(math.isclose(float(k["g0"]),float(r["g0"]),rel_tol=1e-8), "g0 mismatch")
        def err(lhs,rhs):
            return float(abs(M(lhs)-M(rhs))/max(1,abs(M(rhs))))
        ej, ec = [err(t["chain"], r["chain"]) for t in [j,k]]
        ef = err(str(b["dispersion_chain"]), M(j["dispersion"])+M(j["chain"]))
        check(all(v < 1e-7 for v in (ej,ec,ef)), (i,ej,ec,ef))
        state = states[i%6]
        if state == "extra_root":
            for current, saved in [("chain","extra_chain"),("spheres","extra_hs"),
                                   ("dispersion","extra_disp")]:
                check(err(j[current],old[saved]) < 1e-15, "Engine terms changed")
            check(r["N"] > 0 and r["chain"] < 0, "Unexpected correction sign")
        results.append(dict(fluid=name, state=state, T_K=p["T"], density=float(p["c"]),
                            **{key:float(value) for key,value in r.items()},
                            engine=float(j["chain"]), clapeyron=float(k["chain"]),
                            clapeyron_default=float(k["default_chain"]),
                            feos_disp_chain=float(b["dispersion_chain"]),
                            engine_error=ej,clapeyron_error=ec,feos_combined_error=ef))
    if args.output:
        write(args.output,results)
    else:
        check(read(HERE/"mechanism.csv")==[{a:str(v) for a,v in r.items()} for r in results],
              "Table changed")
    for key in ("engine_error","clapeyron_error","feos_combined_error"):
        print(key, max(r[key] for r in results))


if __name__ == "__main__":
    main()
