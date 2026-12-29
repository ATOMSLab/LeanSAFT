# ThermoDerivatives

This library implements the local calculus in TH-03 and a first set of TH-02
properties from the [API map](../LeanSAFT/API-map.md). It uses Mathlib for
analysis and LeanSAFT's scalar interface for algebraic working equations.

From the repository root, run `lake build ThermoDerivatives`. This checks the
proofs and examples. The ordinary `lake build` includes this target.
The existing `lake test` checks the separate execution library.

## TH-03 · From a Jacobian to a physical path

Start with [Calculus.lean](Calculus.lean) in `LeanSAFT.TH03`.

1. `partialAlong` evaluates the Fréchet derivative in a chosen direction.
   `partial_regular`, `partial_commute`, `slices_regular`, `curried_commute`
   and `scalar_commute` use smoothness at the state. This allows energies
   with singularities elsewhere.
2. `State n` is (temperature, volume, vector of species amounts).
   `total_differential` splits a variation of the extensive Helmholtz energy
   into the entropy, pressure and species chemical potential terms.
   The four `maxwell_*` theorems include derivatives in individual amounts.
3. On a two-dimensional slice, `atFixed f g h` is the Jacobian quotient
   for changing `g` at constant `h`. Read `exists_constrained_derivative`
   for its meaning. If `g` and `h` are locally C¹ with nonzero Jacobian
   at the state, the local inverse of `(g,h)` constructs a curve through
   that state. Nearby points on the same level are uniquely recovered
   from their `g` coordinate. The derivative of a differentiable `f`
   along this curve is the quotient. `fixed_second`, `reciprocal`,
   `chain_atFixed` and `cyclic` give the coordinate and conversion rules.

[Examples.lean](Examples.lean) checks two cases.

- `ideal_smooth` and `ideal_muV` treat the ideal energy for finitely many
  species, with positive volume and amounts and positive C² thermal lengths.
  No derivative at an absent species is asserted.
- `VanDerWaals.expansion_example` constructs a reduced isobar through
  (T,V) = (3/2, 2). Its pressure is 33/20, its volume slope is 160/69
  and its expansion coefficient is 80/69. At (1,1),
  `VanDerWaals.critical_obstruction` proves that a differentiable
  volume graph V(T) on the critical isobar is impossible.

## TH-02 · From the extensive energy to working equations

In `LeanSAFT.TH02`, fix the vector of amounts and vary temperature and total volume
using the same energy. Use particle counts with the Boltzmann constant
or moles with the gas constant. Here `n` in the reduced equations is the
total amount, `c = n/V` and `R` denotes the corresponding constant.

| File | Entry points | What to check |
| --- | --- | --- |
| [Responses.lean](Responses.lean) | `fixed_partials`, `isobar`, `heat_capacity_gap` | The two slice derivatives agree with the extensive pressure and entropy. The same local isobar gives the expansion slope and the enthalpy derivative at fixed pressure. |
| [Responses.lean](Responses.lean) | `bulk_formula`, `isothermal_reciprocal`, `isentropic_reciprocal`, `throttle_curve`, `sound_curve` | Bulk moduli and compressibilities, the temperature response at fixed enthalpy, and the pressure derivative with respect to mass density at fixed entropy. Use the mass of the fixed inventory. |
| [Formula.lean](Formula.lean) | `Formula.z`, `p`, `pt`, `pc`, `cv`, `heatP` | Algebraic right-hand sides over `RationalLike`. The proofs concern their real interpretation. |
| [Reduced.lean](Reduced.lean) | `Reduced.extensive`, `energy_rows`, `internal_eq`, `cv_eq`, `response_inputs`, `bulk_eq`, `cp_eq` | Given the representation A = nRT a(T,c) on the fixed slice, derive pressure, entropy, Z, energy functions, pressure derivatives and heat capacities. |
| [Dilute.lean](Dilute.lean) | `Reduced.mu_eq`, `pure_fugacity`, `dilute_reference`, `virial` | Vary the single species amount for the chemical potential. Compare with the ideal gas at the same temperature and pressure. Expand Z through the term in c² with a little-o remainder. |

The reduced split is `a(T,c) = b(T) + log c + r(T,c)`. The reference
scale and fixed composition terms are absorbed in `b`. For the pure-fluid
fugacity identity the ideal concentration is cZ and Z must be positive.
The virial result assumes a C² extension of the residual through zero.
The logarithmic ideal term is only used at positive physical densities.

## Scope

Read the hypotheses of each theorem before using a quotient. Lean defines
division at zero, so evaluating the expression alone cannot establish a
physical derivative. For instance, `isobar` requires a nonzero pressure
derivative with respect to volume. The sound result identifies a squared
speed and leaves its physical positivity to stability conditions.

The reduced representation is an input to these results. Individual EOS
terms still need their own domain and smoothness proofs. Composition
derivatives of reduced mixture models, phase selection, density inversion
and floating-point error bounds are outside this library's present scope.
