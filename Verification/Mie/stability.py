"""Compare the eight Julia diagnostics with Lean's certified ranges."""
import argparse
import csv
from decimal import Decimal as D
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REF = HERE / "reference"


def check(ok, label):
    if not ok:
        raise ValueError(label)


def report(fresh):
    if not fresh:
        return (REF / "stability.txt").read_text(encoding="utf-8")
    subprocess.run(["lake", "build", "Verification.Mie.Stability"], cwd=ROOT, check=True)
    return subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", str(HERE / "StabilityReport.lean")],
        cwd=ROOT, text=True, encoding="utf-8")


def compare(text, path):
    check("sorryAx" not in text, "Unfinished proof")
    deps = dict(re.findall(r"'MieCheck[.]Global[.]([^']+)' depends on axioms: \[([^\]]*)\]", text))
    check(set(deps) == {"lower", "restricted", "combine", "butane_verdict", "ethanol_verdict"},
          "Incomplete theorem report")
    for name, items in deps.items():
        extra = {s.strip() for s in items.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        if name.endswith("_verdict"):
            check(all("native_decide.ax" in x for x in extra) and
                  all(any(k in x for x in extra) for k in ("_scan.", "_checked.", "_saturation.")), name)
        else:
            check(not extra, name)
    windows = {}
    for line in text.splitlines():
        if line.startswith("STABILITY,"):
            _, name, cap, lo, hi, trial = line.split(",")
            windows[name] = D(cap), D(lo), D(hi)
            check(D(lo) < D(trial) < D(hi), name)
    check(set(windows) == {"n-butane", "ethanol"}, "Missing fluid")
    with (HERE / "saturation.csv").open(encoding="utf-8") as inp:
        boxes = {(r["fluid"], r["quantity"]): r for r in csv.DictReader(inp)}
    with path.open(encoding="utf-8") as inp:
        rows = list(csv.DictReader(inp))
    labels = {"low", "recorded", "reference", "high"}
    check(len(rows) == 8 and {(r["fluid"], r["diameter_case"]) for r in rows} ==
          {(f, x) for f in windows for x in labels}, "Expected four diameters per fluid")
    diam = {r["fluid"]: D(r["d_A"]) for r in rows if r["diameter_case"] == "recorded"}
    for r in rows:
        f, label = r["fluid"], r["diameter_case"]
        d = D(r["d_A"])
        if label in ("low", "high"):
            check(abs(d - diam[f]) == D("1e-6"), (f, label))
        check(abs(d - diam[f]) <= D("1e-6"), (f, label))
        cap, lo, hi = windows[f]
        check(cap == D(r["cap_mol_m3"]) and cap < lo < D(r["extra_mol_m3"]) < hi, f)
        for key, field in [("pressure", "p_Pa"), ("vapor", "vapor_mol_m3"), ("liquid", "liquid_mol_m3")]:
            box = boxes[f, key]
            prefix = "gl_" if label == "recorded" else ""
            check(D(r["T_K"]) == D(box["T_K"]) and
                  D(box[prefix+"lower"]) <= D(r[field]) <= D(box[prefix+"upper"]), (f, label, key))
        check(0 < D(r["vapor_mol_m3"]) < D(r["liquid_mol_m3"]) < cap, f)
        check(D(r["min_grid_gap_RT"]) >= 0 and 0 < D(r["extra_eta"]) < 1, f)
        check(abs(D(r["extra_pressure_residual_Pa"])) < D("1e-10") and
              D(r["extra_dpdc"]) > 0 and D(r["extra_G_RT"]) < D(r["G_phase_RT"]), f)
    print("8/8 Julia checks passed. Both extra roots lie below the coexistence potential.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh-lean", action="store_true")
    parser.add_argument("--julia", type=Path, help="installed IsmailThermoEngine project directory")
    args = parser.parse_args()
    text = report(args.fresh_lean)
    if args.julia is None:
        compare(text, HERE / "stability.csv")
    else:
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder) / "stability.csv"
            subprocess.run(["julia", "--startup-file=no", "--threads=1", "--compiled-modules=existing",
                            "--project=" + str(args.julia.resolve()), str(REF / "stability.jl"), str(out)],
                           check=True)
            compare(text, out)


if __name__ == "__main__":
    main()
