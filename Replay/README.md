# Earlier pure-fluid certificates

These source snapshots let a reviewer run the earlier PC-SAFT and soft-SAFT
proofs with the repository toolchain. Their original module names and real
definitions are preserved. Line endings and trailing blank lines were
normalized when importing the snapshot. They are isolated from the new scalar library.
The statements here certify the archived formulas. There is no formal
equivalence theorem transferring these results to `LeanSAFT.Pure`.

## How to run

From the repository root after installing the Lean and Mathlib dependencies,
use Python 3.10 or later. Select a case to avoid rebuilding all four proofs.

```sh
python Replay/check.py --inventory
lake env python Replay/check.py --case pc
lake env python Replay/check.py --case butane
lake env python Replay/check.py --case ethanol
lake env python Replay/check.py --case review
```

The inventory checks [source hashes](sha256.json) after UTF-8 decoding
and newline normalization, then resolves the imports. Only the other
commands invoke Lean. To run all cases and share dependencies use
`lake env python Replay/check.py`. The driver builds each dependency in
order in a temporary directory. The exact 310.5 K review case gets a
separate build because two module names also occur in the 310.523 K case.
The replay needs the project's Lean dependencies. It does not use Julia or
precompiled files from the historical projects. Compiled decision checks require trust in
the Lean native evaluator.

## Which files belong together

- **pc** uses the standalone PC-SAFT global v3 proof. [Stability.lean](Stability.lean)
  combines the branch certificates, the finite checks and an analytic
  estimate at the packing pole. [Global.lean](Global.lean) defines `Stable`
  and [Windows.lean](Windows.lean) gives the intervals. The PC-SAFT files
  sit at this directory's top level.
- **butane** and **ethanol** use the original soft-SAFT JZG study.
  [NButaneJZGStability](LeanSAFT/NButaneJZGStability.lean) and
  [EthanolJZGStability](LeanSAFT/EthanolJZGStability.lean) compare Gibbs
  energies among pressure roots up to the stated segment-density limit.
  They use reduced temperature 1.3225 and different segment energies.
- **review** is the exact 310.5 K ethanol collaboration case. The two
  [review modules](Review/LeanSAFT/) override the corresponding shared
  files for this build. The remaining thirteen sources are shared.
  [EthanolSaturation](Review/LeanSAFT/EthanolSaturation.lean) includes
  pressure, inverse density and a two-branch certificate. The JZG-wide
  theorem for 310.523 K cannot be applied at 310.5 K.

Only the transitive Lean sources required by these four entry points
are included. Keep changes to the current model implementations in
[LeanSAFT/Pure](../LeanSAFT/Pure/).
