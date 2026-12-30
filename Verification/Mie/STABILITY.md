# Gibbs stability depends on the density range

At the previously certified pure-fluid coexistence points, the vapor and
liquid minimize the imposed-pressure potential over the density ranges in
the table. This includes all positive densities with Mie segment packing
fraction η ≤ 0.5. Extending the same claim to **every** density with
0 < η < 1 is false for both fluids. Lean proves the existence of a lower
pressure-root minimum in each high-density interval below.

| Fluid | T (K) | Coexistence pressure bracket (Pa) | Certified minimum for c (mol/m³) | Lower minimum exists in (mol/m³) |
|---|---:|---:|---:|---:|
| n-Butane | 320 | [458336, 458338.2] | (0, 14000] | [25300, 25424] |
| Ethanol (2B) | 310.5 | [15532.72, 15533.01] | (0, 22500] | [38000, 38800] |

The [full potential limit](UNBOUNDED.md) further proves that the
fixed-pressure potential is unbounded below as η approaches one.
This concerns trial densities, without imposing the pressure equation
along the limiting path. The finite lower roots proved here are local minima.

The caps are explicit proof limits chosen for this calculation. They are
neither maximal stability limits nor recommended universal cutoffs.
The proof makes no classification of the intervening gaps. It allows ties
on the bounded scan and makes no claim that the extra minimum is unique
or globally lowest. A mathematical minimum in this extrapolation is not
evidence of a real phase. Experimental accuracy and solids are outside
the homogeneous fluid model.

## Quantifiers and thermodynamic potential

See [Stability.lean](Stability.lean), especially `Verdict`,
`butane_verdict` and `ethanol_verdict`. Each theorem includes the prior
[coexistence and error result](SATURATION.md). For **every** diameter
within 10⁻⁶ Å of the recorded value, and explicitly for the exact BH integral,
the real ten-point rule at the recorded cutoff and the recorded Julia diameter,
there is one coexistence triple in the two specified branch windows. Both
densities and the imposed pressure are allowed to move with diameter.
For each such triple, write the diameter as d and the coexistence pressure as q.

$$
F_q(c) = \log c + \alpha^{\mathrm{res}}(d,c) + \frac{q}{RTc},
\qquad
F_q'(c) = \frac{P(d,c)-q}{RT c^2}.
$$

At a pressure root this potential equals molar Gibbs energy divided by RT,
up to a common temperature-dependent reference. Elsewhere it is the
dimensionless Helmholtz energy plus the imposed pressure-volume term.
Lean compares the two phase values against **all** positive trial densities
up to each cap. The additional, lower minimum satisfies P(d,c) = q with
0 < η < 1. Here η = π m c d³ Nₐ / (6 × 10³⁰) when d is in Å.

## How to review the proof

- [Global.lean](Global.lean) checks a compact high-density interval.
  The interval evaluation verifies regularity throughout the interval.
  At a fixed interior trial (25390 or 38600 mol/m³) the potential is below
  both endpoint values and the vapor value. The compact minimum is therefore
  interior. Its derivative vanishes, so it is an actual pressure root and a
  local minimum below both coexisting phases. This avoids resolving a
  numerically ill-conditioned pressure zero by direct subtraction.
- [Interval.lean](Interval.lean) bounds small exponentials by evaluating
  the lower bound at one eighth of the argument and taking the eighth
  power. Retaining the positive rational endpoint avoids losing it to
  fixed-point rounding before division. A wider proposed log enclosure
  for large inputs must still pass the same real-inequality checks.
- [Scan.lean](Scan.lean) checks five adjacent portions of each finite
  range. Adaptive subdivisions establish increasing pressure around
  the vapor and liquid, and elsewhere either exclude pressure roots or
  bound the potential above the vapor value. The alternative Gibbs test
  uses the lower pressure endpoint because the potential increases with q.
  Failure at the subdivision limit is inconclusive.
- [Stability.lean](Stability.lean) uses those bounds to exclude a better
  minimum. Below the vapor density the potential decreases toward the vapor
  root. Given any positive trial c in the scan, minimize on the compact
  interval from min(c, vapor density) to the cap. Neither endpoint can be
  better, and any interior minimum must be a pressure root. The scan covers
  those alternatives. A separate packing check uses proportionality to
  density at fixed d to include all of 0 < η ≤ 0.5.

## Julia comparison

[The probe](reference/stability.jl) calls the external engine's Mie terms,
2B association and hyperdual derivatives with 256-bit BigFloat evaluation.
The original parameters and several engine constants originate in binary64.
Higher arithmetic precision addresses numerical cancellation, not parameter
uncertainty. The probe recomputes coexistence and bisects the extra pressure
root for the recorded diameter, the saved numerical integral reference and
both diameter endpoints. It also checks 256 trial densities up to each cap.
The grid provides a diagnostic. The interval proofs cover the continuum.

| Recorded diameter case | Extra density (mol/m³) | η | Common reduced potential | Extra reduced potential |
|---|---:|---:|---:|---:|
| n-Butane | 25398.508351 | 0.931285 | 6.05945 | −1.70848 × 10³¹ |
| Ethanol | 38599.390321 | 0.861717 | 2.78282 | −5.74512 × 10⁶ |

In these evaluations the very negative chain term dominates. The
[CSV](stability.csv) includes the chain, hard-sphere and dispersion terms,
pressure residuals and local slopes. The [chain analysis](MECHANISM.md)
checks the small contact denominator over both intervals and distinguishes
the finite dips from the limit as η approaches one. The earlier
saturation solve used a local guess. For this engine the noncubic
`density_scan_upper` scales its argument by the inverse of Nₐ m σ³, so a
scan parameter of 0.95 corresponds to roughly 12466 and 18911 mol/m³,
respectively. It does not mean η = 0.95. Neither extra minimum lies in
those default searches.

## Reproduce from the repository root

```sh
lake build Verification
python Verification/Mie/stability.py
python Verification/Mie/stability.py --fresh-lean --julia /path/to/IsmailThermoEngine
```

The Python replay uses only the standard library and saved reports unless
fresh computation is requested. The final command requires Julia and the
external engine and checks its Mie source and parameter hashes. The
[axiom report](reference/stability.txt) separates the general results from
the concrete instances, which additionally trust compiled `native_decide`
checks. The default theory build remains separate.
