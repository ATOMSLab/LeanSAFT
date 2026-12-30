# Pure-fluid certificates for Paper 1

All four models have [executable formulas](../LeanSAFT/Pure/) and
[fixed-density regression tests](../Execution/Pure.lean). The proofs
of phase equilibrium have different domains. This table distinguishes
a minimum over trial densities from a comparison among pressure roots.

| Model and fluid | T (K) | Pressure interval | What the proof covers |
|---|---:|---:|---|
| [Original SAFT](Original/Stability.lean), n-butane | 320 | [489739.22, 489739.23] Pa | Global minima over all positive densities with η < 1, Chapman diameter |
| Original SAFT, ethanol | 310.5 | [15373.21, 15373.22] Pa | Same domain, Chapman diameter |
| Original SAFT, n-butane | 320 | [461042.50, 461042.52] Pa | Same domain, Clapeyron diameter |
| Original SAFT, ethanol | 310.5 | [14980.88, 14980.89] Pa | Same domain, Clapeyron diameter |
| [PC-SAFT](../Replay/Stability.lean), n-butane | 320 | [457900, 458000] Pa | Global minima over all positive densities with η < 1 |
| PC-SAFT, ethanol | 310.5 | [15675, 15685] Pa | Same domain |
| [SAFT-VR Mie](Mie/STABILITY.md), n-butane | 320 | [458336, 458338.2] Pa | Minima through 14000 mol/m³, including η ≤ 0.5 |
| SAFT-VR Mie, ethanol | 310.5 | [15532.72, 15533.01] Pa | Minima through 22500 mol/m³, including η ≤ 0.5 |
| [soft-SAFT](../Replay/LeanSAFT/NButaneJZGStability.lean), n-butane | 314.35825 | [0.0069063, 0.0069064] reduced | Lowest Gibbs among the three pressure roots through segment density 1.25 |
| [soft-SAFT](../Replay/LeanSAFT/EthanolJZGStability.lean), ethanol | 310.523 | [0.000230, 0.000231] reduced | Same root comparison |
| [soft-SAFT](../Replay/Review/LeanSAFT/EthanolSaturation.lean), ethanol | 310.5 | [0.0002297, 0.0002307] reduced | Unique coexistence pressure on two designated branches |

The two original-SAFT rows per fluid hold parameters fixed and change
the diameter rule. Both use the Cotterman option. The [source audit](Original/)
explains how this differs from the historical Twu fits.
The Mie bounds include the [diameter uncertainty](Mie/SATURATION.md).
The wider mathematical domain admits lower potentials for Mie. See the
[high-density analysis](Mie/UNBOUNDED.md).

In soft-SAFT the reduced quantities are $T^*=T/(ε/k_B)$ and
$p^*=pσ^3/ε$. The JZG comparisons use $T^*=1.3225$ with
$ε/k_B=237.7$ K for n-butane and 234.8 K for ethanol. Neither the
temperatures nor the pressure units in this table are directly
interchangeable across all four families.

## Verification

```sh
lake build
lake test
lake build Verification
python Verification/Original/compare.py
lake env python Replay/check.py
```

The first two commands cover the current scalar definitions and 40
fixed-density checks. The optional Verification library checks original
SAFT and Mie. The [replay driver](../Replay/) checks the historical
PC-SAFT and soft-SAFT proofs in separate module environments. Those
proofs have not been transported to the current scalar definitions.
Numerical decision checks use the native Lean evaluator.

A certificate establishes a property of a specified homogeneous fluid
model. It does not establish experimental accuracy, include solids or
compare all possible thermodynamic models. These results are for pure
fluids only.
