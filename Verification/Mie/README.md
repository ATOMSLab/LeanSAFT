# How much can the Barker–Henderson diameter change SAFT-VR Mie pressure?

For saturation, see [two-branch coexistence](SATURATION.md) and the
[six-output comparison](saturation.csv). Those calculations allow both
phase densities to move. The ten states on this page hold density fixed.
The [Gibbs stability proof](STABILITY.md) establishes the minimum through
η = 0.5 and finds a lower minimum for each fluid at higher density.

For the extrapolation to η → 1, see the [full potential limit](UNBOUNDED.md)
and the [general sign proof and methane and n-octane tests](SIGN.md).
The negative divergence survives removal of the chain term.

The [one-atmosphere bifurcation diagrams and root counts](ISOBARS.md)
compare methane and n-octane with individual Helmholtz terms removed.
The n-octane example includes six certified pressure roots below unit
packing at 100 K with a fixed diameter.

At 310.5 K and 17,917 mol/m³, the Julia engine gives **70,689,580.80 Pa**
for ethanol. Substituting the saved high-precision reference diameter changes
the calculated pressure by **−83.82 Pa**. Lean proves that the absolute change
from the exact integral to the recorded diameter is at most **1,218 Pa**.
The same bound holds for the real-valued ten-point rule at the recorded cutoff.

## Ten checked states

Each pair of densities was selected by targeting packing fractions 0.01 and
0.40 and rounding molar density to an integer. Temperature and density stay
fixed when the diameter changes. These are single-state evaluations, with
no assumption of phase stability or coexistence.

| Fluid | T (K) | Low / dense (mol/m³) | Lean bound, low / dense (Pa) | Julia change, low / dense (Pa) |
|---|---:|---:|---:|---:|
| Methane | 150 | 655 / 26,194 | 0.0272 / 352 | +0.000202 / +2.599 |
| Propane | 300 | 346 / 13,852 | 0.0353 / 573 | −0.000751 / −12.644 |
| n-Butane | 320 | 273 / 10,909 | 0.0286 / 462 | −0.000329 / −5.572 |
| Ethanol (2B) | 310.5 | 448 / 17,917 | 0.803 / 1,218 | −0.055895 / −83.824 |
| Decane | 400 | 116 / 4,652 | 0.0076 / 195 | +0.0000138 / +0.467 |

The last column is reference minus recorded, evaluated in Julia. The
[full table](pressure.csv) also gives each pressure, the diameter inputs,
the derivative at the recorded diameter, the enclosure over the window
and the absolute difference between the two executable pressures. That
last comparison has a maximum of 0.0000117 Pa across these ten states.
It tests implementation agreement with the same diameter convention.

## What Lean proves

Let $r(d,c)$ be the dimensionless residual molar Helmholtz energy at
fixed temperature, with diameter in Å and molar density in mol/m³. The
Barker–Henderson diameter is independent of density at fixed temperature.
Writing the ideal part as a temperature-dependent constant plus log density
in fixed units, the two derivatives are

$$
p(d,c) = c R T (1+c\,\partial_c r(d,c)),\qquad
\partial_d p = c^2 R T\, \partial_d(\partial_c r).
$$

The pure-fluid residual in [VRMie.lean](../../LeanSAFT/Pure/VRMie.lean)
includes hard spheres, the three dispersion orders, chain and optional 2B
association. The derivative includes every occurrence of diameter in these
terms. All five examples use attractive exponent 6. The association energy
and radius ratio are nonzero only for ethanol.

1. [Diameter.lean](Diameter.lean) defines the integral over reduced radius
   from zero to one, the core approximation and the ten-point Gauss–Legendre
   rule with the recorded decimal nodes and weights. Start at `Tight.Certified`
   for the final tolerance of 10⁻⁶ Å. The earlier, coarser cutoff bounds
   in the same file are separate results. We use the FeOS inputs `r₂` and
   `d₂`, stored as exact rationals for their recorded binary64 values.
2. [Interval.lean](Interval.lean) and [Derivatives.lean](Derivatives.lean)
   prove enclosure rules for values, density derivatives and their diameter
   derivatives. Acceptance includes domain checks for operations such as
   division, logarithms and square roots.
3. [Model.lean](Model.lean) checks the expressions against the real
   `Mie.atDiameter` definition. [Run.lean](Run.lean) proves that the
   numerical interval calculation matches this construction.
4. [Pressure.lean](Pressure.lean) connects the density derivative to the
   TH-02 pressure formula in `Fluid.from_helmholtz`. With a successful
   interval check, `pressure_hasDerivAt` encloses the pressure derivative
   in diameter at any interior point. `pressure_error` applies the mean
   value theorem to any two diameters in the checked interval.
5. [Cases.lean](Cases.lean) instantiates `Fluid.certify` with each
   isotherm's diameter proof. A ±2 × 10⁻⁶ Å window around the recorded
   diameter contains the exact integral and both approximations. If the
   bound on the absolute derivative is L Pa/Å throughout the interior,
   each pressure error is at most L × 10⁻⁶ Pa. A narrower neighborhood
   checks pressure and its derivative at the recorded value.

For example, `ethanol_dense` uses L = 1,218,000,000 Pa/Å. The accepted
interval covers all intermediate diameters. Sampling 21 diameters in
Julia is a separate diagnostic. A failed interval check is inconclusive.
For dilute decane the first proposed 6,600 Pa/Å limit failed and 7,600
Pa/Å passed.

## Reproduce from the repository root

```sh
lake build Verification
python Verification/Mie/compare.py
python Verification/Mie/compare.py --fresh-lean --output .lake/replay.csv
```

The optional Lake target checks the proofs. The second command uses only
Python's standard library and the saved reports to check the committed CSV.
The third rebuilds the target and runs [Report.lean](Report.lean) and
[Numerics.lean](Numerics.lean) against the saved Julia output. Report
emits outward-rounded endpoints in millionths of Pa or Pa/Å and prints
the axiom dependencies. Numerics emits binary64 bits for the independent
Lean executable calculation using a unit density seed.

With Julia on PATH and the external IsmailThermoEngine project and its
dependencies already installed, regenerate both sides using

```sh
python Verification/Mie/compare.py --fresh-lean --julia /path/to/IsmailThermoEngine --output .lake/combined.csv
```

[pressure.jl](reference/pressure.jl) checks the SHA-256 values of the
engine's Mie source and Lafitte parameter file against [julia.json](reference/julia.json).
It seeds density and diameter independently, checks the ordinary engine
pressure and compares the mixed derivative with a centered difference
using a 10⁻⁵ Å step. It reads the FeOS reference diameter from the earlier
[BH benchmark](reference/benchmark.csv). This reference is numerical.
The pressure proof uses the integral directly. The saved [Julia output](reference/sensitivity.json)
and [Lean report](reference/lean.txt) allow a comparison without installing
the external engine. See the [model notes](../../LeanSAFT/Pure/README.md)
for the formula sources and the separate 32-state regression suite.

## Trust and scope

The six general results audited by Report use the standard Lean axioms
`propext`, `Classical.choice` and `Quot.sound`. The ten state theorems
also rely on `native_decide` for the diameter and pressure checks, so the
compiled evaluation is part of the trust base. This target is separate
from the default theory build. The real-valued bounds cover diameter
substitution only. They do not verify cutoff selection by Halley iteration,
end-to-end floating-point rounding, other temperatures or densities, or
agreement with experiment.
