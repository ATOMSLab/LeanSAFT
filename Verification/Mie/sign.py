"""Independent integral check of Sign.lean. Requires mpmath, writes CSV to stdout."""
import csv
import sys
import mpmath as mp

mp.mp.dps = 60
D = mp.mpf


def calculate(name, m, sigma, e, r, T, recorded, lo, hi):
    """Integrate radial moments directly, without the closed forms used in Lean."""
    a = D(6)
    C = r / (r - a) * (r / a) ** (a / (r - a))
    beta = C * e / T
    d = sigma * mp.quad(lambda y: -mp.expm1(-beta * (y**(-r) - y**(-a))),
                        [0, D(".75"), D(".90"), 1])
    x = sigma / d

    def moment(lam):
        return x**lam * mp.quad(lambda y: y**(2-lam) * (D(".5") - 9*(y-1)), [1, x])

    chain = (1-m) * D(5)/6 * (x-1)**2 * (x+2)
    dispersion = 12 * m * beta * (moment(a) - moment(r))
    K = chain + dispersion
    assert abs(d - recorded) < D("1e-6")
    assert 1 < x <= D(10)/9 and lo < K < hi and dispersion < 0
    return [name, T, m, d, x, chain, dispersion, K]


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "T_K", "m", "BH_A", "sigma_over_d", "K_chain",
                     "K_without_chain", "K_full"])
    # Alsaifi et al. (2019), Table 1. Temperatures and segment control are ours.
    cases = [
        ("methane", "1", "3.7412", "153.36", "12.65", "150",
         "2051966170548923/562949953421312", "-0.0534", "-0.0522"),
        ("n-octane", "2.6253", "4.4696", "369.18", "17.378", "400",
         "4919431600663219/1125899906842624", "-0.1239", "-0.1224"),
        ("octane segment control", "1", "4.4696", "369.18", "17.378", "400",
         "4919431600663219/1125899906842624", "-0.0464", "-0.0458"),
    ]
    for name, *values in cases:
        row = calculate(name, *map(D, values))
        writer.writerow([name] + [mp.nstr(v, 15) for v in row[1:]])


if __name__ == "__main__":
    main()
