"""Check Julia saturation against Lean's two-branch diameter enclosures."""
import argparse
import csv
from fractions import Fraction
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REF = HERE / "reference"


def require(ok, name):
    if not ok:
        raise ValueError(name)


def report(fresh):
    if not fresh:
        return (REF / "saturation.txt").read_text(encoding="utf-8")
    subprocess.run(["lake", "build", "Verification.Mie.Refined"], cwd=ROOT, check=True)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                            str(HERE / "SatReport.lean")], cwd=ROOT, check=True,
                            stdout=subprocess.PIPE, text=True, encoding="utf-8")
    return result.stdout


def engine(path):
    if not path:
        return json.loads((REF / "saturation.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as folder:
        for file in ["saturation.jl", "benchmark.csv", "julia.json"]:
            shutil.copyfile(REF / file, Path(folder) / file)
        subprocess.run(["julia", "--startup-file=no", "--threads=1", "--compiled-modules=existing",
                        "--project=" + str(path.resolve()), str(Path(folder) / "saturation.jl")],
                       check=True)
        return json.loads((Path(folder) / "saturation.json").read_text(encoding="utf-8"))


def compare(text, data):
    audit = re.findall(r"'MieCheck[.]([^']+)' depends on axioms: \[([^\]]*)\]", text)
    require(len(audit) == 7 and "sorryAx" not in text, "Missing or incomplete Lean proofs")
    for name, deps in audit:
        extras = {d.strip() for d in deps.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        require(all("native_decide.ax" in d for d in extras)
                and len(extras) == (4 if name in {"Examples.butane_error", "Examples.ethanol_error"} else 0), name)
    boxes = {}
    for line in text.splitlines():
        if line.startswith("SAT,"):
            _, name, ok, *values = line.split(",")
            require(ok == "true" and name not in boxes, name)
            boxes[name] = list(map(Fraction, values))
    require(len(data) == 2 and {r["name"] for r in data} == set(boxes) == {"n-butane", "ethanol"},
            "Expected both cases")
    rows = []
    for r in data:
        name = r["name"]
        T, d, lo, hi, *rest = boxes[name]
        base, ref, sat = r["base"], r["reference"], r["native"]
        require(sat["status"] == "converged", name)
        require(T == r["T"] and d == base["d"] and lo <= ref["d"] <= hi, name)
        require(len(rest) == 20 and min(rest[-2:]) > 0, name)
        for point in [base, ref]:
            a, b = point["vapor"], point["liquid"]
            require(0 < point["v"] < point["l"] and min(a["pc"], b["pc"]) > 0, name)
            require(abs(a["p"]-b["p"]) < 2e-4 and abs(a["g"]-b["g"]) < 1e-10, name)
        for i, (key, prop, unit) in enumerate([("p", "pressure", "Pa"),
                                               ("v", "vapor", "mol/m3"),
                                               ("l", "liquid", "mol/m3")]):
            a, b, width = rest[2*i], rest[2*i+1], rest[6+i]
            require(b-a == width and all(a <= point[key] <= b for point in [sat, base, ref]),
                    (name, prop))
            qa, qb, cap = rest[9+2*i], rest[10+2*i], rest[15+i]
            require(a <= qa <= qb <= b and cap == max(b-qa, qb-a), (name, prop))
            require(qa <= sat[key] <= qb and qa <= base[key] <= qb, (name, prop))
            require(abs(sat[key] - base[key]) < (0.0002 if i == 0 else 1e-6), (name, prop))
            rows.append(dict(fluid=name, T_K=float(T), quantity=prop, unit=unit,
                             lower=float(a), upper=float(b), gl_lower=float(qa), gl_upper=float(qb),
                             certified_abs_change=float(cap),
                             julia_native=sat[key], julia_recorded=base[key],
                             julia_reference=ref[key], reference_minus_recorded=ref[key]-base[key]))
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh-lean", action="store_true")
    parser.add_argument("--julia", type=Path, help="external IsmailThermoEngine project")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rows = compare(report(args.fresh_lean), engine(args.julia))
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if args.output:
        args.output.write_text(out.getvalue(), encoding="utf-8")
    elif not (args.fresh_lean or args.julia):
        require(out.getvalue() == (HERE / "saturation.csv").read_text(), "Saved table changed")
    print("6/6 quantities enclosed at both diameters. Both native saturation solves converged.")


if __name__ == "__main__":
    main()
