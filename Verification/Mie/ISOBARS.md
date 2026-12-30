# Pressure roots at one atmosphere

We recover the main folds in Figures 3–4 of [Alsaifi et al. (2019)](https://doi.org/10.1021/acs.iecr.8b04656).
There are additional branches in the calculation. In particular, Lean proves
**at least six distinct roots below unit packing for n-octane at 100 K** at
the stated fixed diameter. The paper reports a maximum of five. We cannot
reproduce that maximum under the conventions here.

![Isobars and selected folds](isobars.png)

## What was compared

Use 101325 Pa, molar density c in mol/m³, and the pure nonassociating
parameters in Table 1. For the reduced axes we use the NIST Chemistry
WebBook experimental averages for Tc and the Ambrose and Tsonopoulos
values for Vc. The paper specifies experimental scaling without listing
the exact scale choices next to these plots.

| Fluid | m | σ (Å) | ε/kB (K) | λr | λa | Tc (K) | Vc (cm³/mol) |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Methane](https://webbook.nist.gov/cgi/cbook.cgi?ID=C74828&Mask=4) | 1 | 3.7412 | 153.36 | 12.650 | 6 | 190.6 | 98.60 |
| [n-Octane](https://webbook.nist.gov/cgi/cbook.cgi?ID=C111659&Mask=4) | 2.6253 | 4.4696 | 369.18 | 17.378 | 6 | 568.9 | 492 |

The model is [Lafitte et al. (2013)](https://doi.org/10.1063/1.4819786)
as implemented in [VRMie.lean](../../LeanSAFT/Pure/VRMie.lean).
We follow the weighted difference in Lafitte Eq. 34. The supplied 2019
article prints a different grouping of the B corrections in Appendix
Eq. A.10. We have no evidence about the authors' software implementation.
The test is an independent reconstruction using their parameters.

The plots use Tr = T/Tc, Vr = 1/(c Vc). Positive ∂P/∂c at fixed T means
local mechanical stability only. We have no phase-equilibrium or global
Gibbs conclusion from these roots. The density range is intentionally
extreme. Even a root below η = 1 can be outside fluid applicability.

### Numerical turning points

The entries come from solving P = 101325 Pa and ∂P/∂c = 0 numerically.
They are recorded in [turns.csv](turns.csv). The selected isotherms for
the formal tests are ours. Lean does not certify fold coordinates or
continuation between temperatures.

| Fluid and feature | Lower T (K) | Upper T (K) | Comparison |
|---|---:|---:|---|
| Methane main branch | 47.827 | 176.552 | Upper S in Fig. 3 |
| Methane high-density cluster | 112.331 | 141.509 | Two turning points around Vr = 0.15 in Fig. 3, both above unit packing |
| Methane cold pair | — | 27.251 | Additional low-T structure in our scan, tested at 20 K |
| n-Octane low-temperature loop | 59.777 | 166.445 | Reversed S in Fig. 4 |
| n-Octane main vapor–liquid branch | 215.069 | 539.122 | Upper S in Fig. 4 |

## What the term deletions establish

Each deletion is performed **before differentiating the Helmholtz energy**.
The ideal and hard-sphere contributions, m, diameter and mapping of
density to packing are unchanged. D1, D2 and D3 denote the three additive
dispersion orders. Removing them retains the perturbation moments used
inside the chain contact function. The hard-sphere control removes both
connectivity and all three orders.

![Isothermal root comparisons](ablations.png)

### Exact root counts in matched density windows

[IsobarWindows.lean](IsobarWindows.lean) proves these counts on the
half-open intervals (lo, hi] in mol/m³. Each column uses the same window.
A zero rules out every root in that window. It cannot rule out a displaced
root elsewhere.

| Fluid, T and c window | Full | No chain | No dispersion | No D1 | No D2 | No D3 | Hard spheres |
|---|---:|---:|---:|---:|---:|---:|---:|
| Methane, 120 K, (61600, 61700] | 1 | 1 | 0 | 0 | 1 | 1 | 0 |
| Methane, 120 K, (66250, 66700] | 3 | 3 | 0 | 1 | 1 | 3 | 0 |
| n-Octane, 100 K, (4700, 4850] | 1 | 0 | 0 | 0 | 1 | 1 | 0 |

* Methane has m = 1. Lean proves that deleting the chain leaves pressure
  identical. Its dense crossing below unit packing depends on D1 in
  this test. In the cluster beyond unit packing, either D1 or D2 removal
  reduces three roots to one. The surviving root is around 66343 after
  D1 removal and 66454 after D2 removal.
* In n-octane's low-temperature loop the middle root moves from about
  4746 to 4839 without D2 and to 4706 without D3. Deleting either the
  chain or D1 clears the entire window. This supports a role for both
  terms in this pressure balance. The tests do not attribute the whole
  phase envelope to either term alone.
* [Isobar.lean](Isobar.lean) includes further disjoint brackets. For example,
  at 100 K chain removal still leaves an n-octane root near 7244 and one
  near 13583. At 20 K methane has roots near 10194 and 16533 which leave
  those particular intervals when D3 is deleted. The cold methane tests
  are local. They do not certify disappearance over a whole branch.

### The two n-octane roots that require special care

[IsobarScaled.lean](IsobarScaled.lean) proves `at_least_six` at 100 K,
101325 Pa and d = 4.436007988880 Å. Each closed interval contains a
pressure root. Lean checks that the six intervals are pairwise separated
and all the indicated roots have 0 < η < 1.

| c bracket (mol/m³) | Approximate η | Numerical slope sign |
|---|---:|:---:|
| [1590, 1605] | 0.115375 | + |
| [4740, 4755] | 0.342986 | − |
| [7390, 7400] | 0.534433 | + |
| [10910, 10970] | 0.790484 | − |
| [13561.730, 13561.731] | 0.979987 | + |
| [13831.476, 13831.477] | 0.999480 | − |

For **each of the last two windows** Lean proves existence with all
terms, with D1, D2 or D3 individually deleted, and with all three
dispersion terms deleted. It proves absence throughout both closed
windows with the chain removed. The test concerns the contact contribution
as a whole. No uniqueness claim is made for these two windows.

Direct exponentiation fails here. Write the energy as
$B+(1-m)(L+N/\exp L)$ where $L$ is the hard-sphere log contact.
With primes denoting derivatives with respect to c at fixed T and d,
the scaled residual is

$$
Q=\exp(L)(P-P_0)
=cRT\{\exp(L)+c[\exp(L)B'+(1-m)(\exp(L)L'+N'-NL')]\}-P_0\exp(L).
$$

Lean proves this identity, continuity on the bracket, opposite endpoint
signs and the existence of a zero. It uses $0<\exp(L)\le10^{-20}$
at the endpoints. Since the multiplier is positive, Q and the original
pressure residual have exactly the same zeros. There is no clipping.
These roots and the [asymptotic loss of a lower bound](SIGN.md) answer
different questions. A negative limiting coefficient can persist after
connectivity is removed even when individual finite-pressure roots move
or disappear.

## Scope and reproducibility

[Isobar.lean](Isobar.lean) proves that the masked model at full settings
agrees with the production EOS. `Trial.count_ok` certifies a finite root
set of exactly the reported cardinality. It excludes zero by interval
evaluation or a centered slope enclosure, certifies a single crossing by
continuity and a strict slope, and joins disjoint half-open intervals.
Exhausting the depth budget returns no certificate. All generic counting
and scaling proofs use standard Lean axioms. Numerical acceptance checks
also trust `native_decide`.

* Fixed diameters in Å are 3.659570455071 for methane at 120 K,
  3.723214165311 for methane at 20 K and 4.436007988880 for n-octane
  at 100 K. They are rounded from numerical integration. At 120 K Lean
  certifies one methane root in each of ten disjoint windows (`ten`).
  Four are below unit packing and six are on the pole-separated
  algebraic continuation. This gives a lower bound on the total count.
* [IsobarDiameter.lean](IsobarDiameter.lean) additionally covers a closed
  ±0.000001 Å band containing the exact Barker–Henderson integral for
  methane at 120 K and n-octane at 100 K. For methane the proof covers
  nine of the ten full-model crossings and the D1 test near c = 61657.
  For n-octane it covers the first four crossings, including the middle
  root with D2 or D3 deleted and exclusion of the middle window without
  chain, without D1, or without all dispersion. These are existence and
  exclusion results. The exact cardinalities in the table and the six-root
  theorem are for the fixed decimal diameters. The tenth methane crossing
  and last two n-octane crossings have no full-band certificate here.
* The [numerical scan](bifurcation.py) integrates the BH diameter by
  adaptive quadrature. It uses complex-step density derivatives and
  searches 1e−9 ≤ η ≤ 6 on 0.05 ≤ Tr ≤ 3. It partitions at η = 1
  and the positive real zeros of each effective packing denominator.
  Close to the pole a positive rescaling in exact arithmetic avoids
  overflowing the inverse contact term. The numerical scan detects sign
  changes, can miss tangent or closely spaced roots and does not prove
  completeness. Turning points use a separate two-equation solve.
* Above η = 1 the monomer formula needs no log contact. For the chain
  plots we continue the pressure algebra with the derivative of
  log|1−η| and the signed inverse contact factor (1−η) exp(−poly).
  This convention only serves to compare extrapolated branches. There
  is no claim of a real physical chain free energy there. Grey roots
  are never used in the n-octane six-root theorem.
* [check_isobars.py](check_isobars.py) independently integrates radial
  moments and differentiates the scalar energy with 86 decimal digits
  using mpmath. It verifies opposite signs at ±1e−9 in packing about the
  numerical candidates on the selected isotherms. The 20 K check covers
  η < 0.3. The 100 K check excludes the above-pole continuation.
  [pressure_signs.csv](pressure_signs.csv) contains the endpoint residuals
  in Pa. Read extremely large entries as scientific-notation strings.
  [isobars.csv.gz](isobars.csv.gz) contains the entire sampled diagram
  and deletion scans. `eta_error_est` is a local numerical diagnostic.

From the repository root run

```sh
lake build Verification
python -B Verification/Mie/bifurcation.py
python -B Verification/Mie/check_isobars.py
python -B Verification/Mie/plot_isobars.py
```

The numerical scripts were run with Python 3.12, NumPy 2.4.6,
SciPy 1.18.0, mpmath 1.3.0 and Matplotlib 3.11.1. The Python commands
regenerate the CSV files and figures. The Lean build needs none of them.
For just these certificates build `Verification.Mie.IsobarWindows`
and `Verification.Mie.IsobarScaled` together.
