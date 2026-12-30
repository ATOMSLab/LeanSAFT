"""Standalone Lean 4.35 replays. Run from the repository with lake env python Replay/check.py."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import hashlib
import json

ROOT = Path(__file__).resolve().parent
TARGETS = {
    "pc": "Stability",
    "butane": "LeanSAFT.NButaneJZGStability",
    "ethanol": "LeanSAFT.EthanolJZGStability",
    "review": "LeanSAFT.EthanolSaturation",
}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", re.M)


def closure(keys, review):
    modules = {}

    def visit(name):
        if name in modules or name.split(".")[0] in {"Mathlib", "Init", "Std", "Lean", "Batteries"}:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        base = ROOT / "Review" if review and (ROOT / "Review" / rel).is_file() else ROOT
        code = (base / rel).read_text(encoding="utf-8")
        for dependency in IMPORT.findall(code):
            visit(dependency)
        modules[name] = (base, rel)

    for key in keys:
        visit(TARGETS[key])
    return modules


def run(keys, review, inventory):
    modules = closure(keys, review)
    print(", ".join(keys), len(modules), "modules", flush=True)
    if inventory:
        return
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        env = os.environ.copy()
        # Prior projects used the same module names for two different temperatures.
        deps = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(out), *deps])
        for name, (base, rel) in modules.items():
            target = (out / rel).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print("Checking", name, flush=True)
            subprocess.run(["lean", "-o", str(target), str(rel)], cwd=base, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=TARGETS)
    parser.add_argument("--inventory", action="store_true", help="resolve imports without running Lean")
    args = parser.parse_args()
    manifest = json.loads((ROOT / "sha256.json").read_text(encoding="utf-8"))
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(
        p.read_text(encoding="utf-8").encode("utf-8")).hexdigest() for p in ROOT.rglob("*.lean")}
    if actual != manifest:
        raise ValueError("Replay sources differ from the recorded snapshot")
    print(f"Matched {len(actual)} source hashes", flush=True)
    selected = [args.case] if args.case else list(TARGETS)
    common = [k for k in selected if k != "review"]
    if common:
        run(common, False, args.inventory)
    if "review" in selected:
        run(["review"], True, args.inventory)
