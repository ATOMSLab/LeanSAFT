"""Reproduce the ten-state pressure table. Only the standard library is required."""
from pathlib import Path
import argparse
import csv
import io
import json
import math
import re
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REF = HERE / "reference"


def require(test, name):
    if not test:
        raise ValueError(name)


def from_bits(n):
    return struct.unpack(">d", int(n).to_bytes(8, "big"))[0]


def lean_output(fresh):
    if not fresh:
        return (REF / "lean.txt").read_text(encoding="utf-8")
    subprocess.run(["lake", "build", "Verification"], cwd=ROOT, check=True)
    chunks = []
    for source in ("Report.lean", "Numerics.lean"):
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(HERE / source)],
            cwd=ROOT, text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True)
        chunks.append(result.stdout)
    return "\n".join(chunks)


def reference(engine):
    if not engine:
        return json.loads((REF / "sensitivity.json").read_text())
    # The probe writes its output next to the input files.
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        for name in ("pressure.jl", "julia.json", "benchmark.csv"):
            shutil.copyfile(REF / name, tmp / name)
        subprocess.run(["julia", "--startup-file=no", "--threads=1", "--compiled-modules=existing",
                        "--project=" + str(engine.resolve()), str(tmp / "pressure.jl")],
                       check=True)
        return json.loads((tmp / "sensitivity.json").read_text())


def compare(text, rows):
    require("sorryAx" not in text, "Unfinished proof")
    audit = re.findall(r"'MieCheck[.]([^']+)' depends on axioms: \[([^\]]*)\]", text)
    require(len(audit) == 16, "Expected six analytic and ten instance reports")
    for name, axioms in audit:
        deps = {s.strip() for s in axioms.split(",")}
        extras = deps - {"propext", "Classical.choice", "Quot.sound"}
        n = 0 if name.startswith("Fluid.") else 2
        require(len(extras) == n and all("native_decide.ax" in s for s in extras), name)
    limits = {(name, int(c)): int(L) for name, c, L in re.findall(
        r": (\w+)[.]Certified (\d+) (\d+)", (HERE / "Cases.lean").read_text(encoding="utf-8"))}
    bounds, computed = {}, {}
    for line in text.splitlines():
        if line.startswith("MIE,"):
            _, name, c, ok, *ends = line.split(",")
            require(ok == "true" and len(ends) == 6, line)
            bounds[name, int(c)] = [int(v)/1e6 for v in ends]
        if line.startswith("FLOAT,"):
            _, name, c, d, p = line.split(",")
            computed[name, int(c)] = (from_bits(d), from_bits(p))
    require(len(limits) == len(rows) == 10 and bounds.keys() == computed.keys() == limits.keys(),
            "Missing or extra states")
    out = []
    for r in rows:
        key = r["name"].replace("-", "_"), r["c"]
        plo, phi, dlo, dhi, slo, shi = bounds[key]
        d_lean, p_lean = computed[key]
        z, ref = r["z"], r["refpoint"]
        dp = ref["p"] - z["p"]
        L = limits[key]
        # Observed agreement with a second implementation is a separate check.
        require(plo <= z["p"] <= phi and dlo <= z["pd"] <= dhi, key)
        require(-L <= slo <= dlo <= dhi <= shi <= L, key)
        require(abs(d_lean-z["d"]) < 1e-12, key)
        require(abs(p_lean-r["baseline"]) < 0.01, key)
        require(abs(dp) <= L/1e6, key)
        require(math.isclose(z["pd"], r["fd"], rel_tol=1e-5, abs_tol=1e-3), key)
        out.append(dict(fluid=r["name"], T_K=r["T"], c_mol_m3=r["c"],
                        d_recorded_A=z["d"], d_lean_A=d_lean, d_reference_A=ref["d"],
                        p_lean_Pa=p_lean, p_julia_Pa=r["baseline"],
                        abs_lean_julia_Pa=abs(p_lean-r["baseline"]),
                        p_at_recorded_lower_Pa=plo, p_at_recorded_upper_Pa=phi,
                        dP_dd_julia_Pa_A=z["pd"], dP_dd_fd_Pa_A=r["fd"],
                        dP_dd_recorded_lower_Pa_A=dlo, dP_dd_recorded_upper_Pa_A=dhi,
                        dP_dd_window_lower_Pa_A=slo, dP_dd_window_upper_Pa_A=shi,
                        observed_reference_minus_recorded_Pa=dp,
                        certified_abs_dP_dd_Pa_A=L, certified_abs_delta_Pa=L/1e6))
    require(len({(r["fluid"], r["c_mol_m3"]) for r in out}) == 10, "Duplicate state")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fresh-lean", action="store_true")
    ap.add_argument("--julia", type=Path, help="path to the external IsmailThermoEngine")
    ap.add_argument("--output", type=Path, help="save the comparison under this name")
    args = ap.parse_args()
    rows = compare(lean_output(args.fresh_lean), reference(args.julia))
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if args.output:
        args.output.write_text(buf.getvalue(), encoding="utf-8")
    elif not (args.fresh_lean or args.julia):
        require(buf.getvalue() == (HERE/"pressure.csv").read_text(), "Saved table changed")
    print("10/10 states checked. Maximum absolute pressure difference (Pa)",
          max(r["abs_lean_julia_Pa"] for r in rows))


if __name__ == "__main__":
    main()
