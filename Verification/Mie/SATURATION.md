# Pure SAFT-VR Mie saturation with diameter uncertainty

At a specified temperature we solve for pressure and **both** densities.
For each allowed diameter there is exactly one triple in the stated
windows with equal pressure and equal molar Gibbs energy. Both branches
have increasing pressure. The [separate stability proof](STABILITY.md)
establishes global minimality through η = 0.5 and disproves it on the
full mathematical range 0 < η < 1 for both fluids.

## What is in the intervals?

[The comparison](saturation.csv) uses pressure in Pa and molar density in
mol/m³. The outer windows contain solutions for the exact Barker–Henderson
integral, the real-valued ten-point rule at the recorded FeOS cutoff and
the binary64 diameter returned by Julia, interpreted as an exact rational.
The inner windows are checked separately for the latter two diameters.

| Fluid and T | Output | Outer window | Quadrature window | Absolute error bound |
|---|---|---|---|---:|
| n-Butane, 320 K | Pressure | 458336 – 458338.2 | 458337.059 – 458337.066 | 1.141 |
| | Vapor density | 190.39865 – 190.39975 | 190.399193 – 190.399198 | 0.000557 |
| | Liquid density | 9412.921 – 9412.934 | 9412.92738 – 9412.92743 | 0.00662 |
| Ethanol, 310.5 K | Pressure | 15532.72 – 15533.01 | 15532.8666 – 15532.8677 | 0.1477 |
| | Vapor density | 6.08781 – 6.08794 | 6.0878732 – 6.0878737 | 0.0000668 |
| | Liquid density | 16802.57 – 16802.61 | 16802.58998 – 16802.59012 | 0.02012 |

## How the diameter error reaches the phase densities

Let $c$ denote molar density. At fixed $T$ and $d$, write the residual
Helmholtz energy divided by $RT$ as $r(d,c)$. The same pressure as in the
[fixed-density proof](README.md) and the reduced Gibbs potential are

$$
P(c)=cRT(1+c\,r_c),\qquad
G(q,c)=\log c+r(d,c)+\frac{q}{RTc}.
$$

A common temperature-dependent reference cancels when comparing phases.
The log uses the numerical density in mol/m³. Differentiation gives

$$
\partial_c G(q,c)=\frac{P(c)-q}{RT c^2}.
$$

1. [Derivatives](Derivatives.lean) carries the derivative in density along
   either a varying-diameter or a varying-density path. [Slope](Slope.lean)
   bounds changes between two points by the mean value theorem. Its
   `Fluid.P_eq` connects the pressure to the existing TH-02 implementation.
2. [Phase](Phase.lean) starts at the center of a density box and bounds
   pressure and residual energy as diameter varies. It then bounds pressure
   changes across the whole density box. The slope is positive and the
   endpoint pressures span the proposed pressure range for every diameter.
   The resulting pressure bounds also enclose the Gibbs derivative above.
3. [Branches](Branches.lean) reuses the two-branch argument from soft-SAFT.
   The root minimizes the potential on its branch, and the vapor-minus-liquid
   Gibbs difference increases strictly with pressure because the vapor has
   larger molar volume. The sign checks at opposite ends of the pressure
   bracket therefore give existence and uniqueness.
4. [Saturation](Saturation.lean) proves this for every diameter within
   10⁻⁶ Å of the recorded diameter and applies the earlier integral
   certificate. [Refined](Refined.lean) repeats the branch proof within
   2 × 10⁻⁹ Å of the recorded diameter and checks that this includes the
   real ten-point expression. The original 10⁻¹⁰ Å trial was inconclusive.
   Uniqueness in the larger box identifies the same solution in both checks.
5. For each output, if the integral solution belongs to $[a,b]$ and the
   quadrature solution belongs to $[u,v]$, the certified absolute difference
   is at most $\max(b-u,v-a)$. Both phase densities move with diameter.
   No fixed-density pressure error is treated as a saturation pressure error.

## Compare with the Julia engine

[The Julia probe](reference/saturation.jl) checks the saved hashes of the
SAFT-VR Mie source and Lafitte parameter file. It solves equal pressure and
equal Gibbs energy with Newton iteration using the engine's Helmholtz terms
and density derivatives, once with the recorded diameter and once with the
reference diameter from [the earlier integral comparison](reference/benchmark.csv).
It uses the recorded-diameter solution to seed the engine's
`saturation_pure` and checks convergence with the Python replay. The
native solve and the Newton calculation share the same equation of state
and nearby starting values. The reference diameter is numerical and is
rounded to binary64 for the Julia calculation.

The CSV records both Julia solves, the reference substitution and the
signed reference-minus-recorded changes. For example, at 310.5 K the
ethanol saturation pressure decreases by 0.00831 Pa and its liquid
density increases by 0.001099 mol/m³ in Julia.

From the repository root run

```sh
lake build Verification
python Verification/Mie/saturation.py
python Verification/Mie/saturation.py --fresh-lean --output .lake/sat.csv
```

To regenerate both sides with the user's external engine installed, run

```sh
python Verification/Mie/saturation.py --fresh-lean --julia /path/to/IsmailThermoEngine --output .lake/both.csv
```

[SatReport](SatReport.lean) prints exact rational endpoints, bounds,
rounded-down pressure slope lower limits and axiom dependencies. The
saved-output replay checks all six outputs against the
[Lean report](reference/saturation.txt) and [Julia results](reference/saturation.json).
The five audited general lemmas use standard Lean axioms. The two final
theorems, `butane_error` and `ethanol_error`, each also depend on four
compiled `native_decide` checks. These cover the integral, the real
quadrature, and the two sets of phase windows.

The bounds concern diameter substitution at one temperature per fluid with
fixed parameters, including 2B association for ethanol. They exclude cutoff
selection, full solver roundoff, parameter uncertainty and experimental
model error. The saturation calculations do not require a mixture model.
