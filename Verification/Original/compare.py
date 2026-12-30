"""Compare a Julia CSV to the actual compiled boxes. Run after lake build Verification.Original.Stability."""
import csv
from decimal import Decimal
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
DEFAULT = ROOT / "Execution/Reference/original.csv"
FLUIDS = {"butane": Decimal("320"), "ethanol": Decimal("310.5")}
RULES = {"ogSAFT": "Julia", "Chapman1990": "Paper"}


def comparison(path):
    """Emit Lean checks using only validated names and positive decimal literals."""
    checks = ["import Verification.Original.Stability", "open OriginalCheck.Examples",
              "#print axioms OriginalCheck.Box.certified",
              "#print axioms OriginalCheck.Tail.pole",
              "#print axioms OriginalCheck.combine"]
    remaining = {(fluid, rule) for fluid in FLUIDS for rule in RULES}
    with path.open(encoding="utf-8-sig", newline="") as source:
        for row in csv.DictReader(source):
            fluid, rule = row["fluid"], row["diameter"]
            if (fluid, rule) not in remaining or Decimal(row["T_K"]) != FLUIDS[fluid]:
                raise ValueError(f"Unexpected, duplicate or wrong-temperature row for {fluid}/{rule}")
            remaining.remove((fluid, rule))
            box = fluid + RULES[rule]
            for key, field in [("p_Pa", "p"), ("v_mol_m3", "v.x"), ("l_mol_m3", "l.x")]:
                value = Decimal(row[key])
                if not value.is_finite() or value <= 0:
                    raise ValueError(f"Invalid {key} for {box}")
                interval = f"{box}.{field}"
                checks.append(f"#guard decide ({interval}.lo ≤ {value:f} ∧ {value:f} ≤ {interval}.hi)")
    if remaining:
        raise ValueError(f"Missing cases {remaining}")
    for fluid in FLUIDS:
        for mode in ["chapman", "clapeyron"]:
            checks.append(f"#print axioms OriginalCheck.Examples.{fluid}_{mode}_global")
    return "\n".join(checks) + "\n"


if __name__ == "__main__":
    code = comparison(Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT)
    with TemporaryDirectory() as directory:
        script = Path(directory) / "Compare.lean"
        script.write_text(code, encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(script)], cwd=ROOT, check=True)
    print("All four Julia triples fall inside the Lean boxes (12/12 values).")
