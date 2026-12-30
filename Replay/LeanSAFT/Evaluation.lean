module

@[expose] public section

/-! Shared evaluation formulas. The proof modules specialize these definitions to
real numbers. The command-line executable specializes them to `Float`. -/

namespace LeanSAFT

/-- Carnahan–Starling compressibility for an equal-diameter hard-sphere fluid. -/
def csZ [OfNat α 1] [Add α] [Sub α] [Div α] [HPow α Nat α] (eta : α) : α :=
  (1 + eta + eta ^ (2 : Nat) - eta ^ (3 : Nat)) / (1 - eta) ^ (3 : Nat)

/-- Reduced residual Helmholtz energy per hard sphere, in units of k_B T. -/
def csAlpha [OfNat α 1] [OfNat α 3] [OfNat α 4] [Mul α] [Sub α] [Div α]
    [HPow α Nat α] (eta : α) : α :=
  (4 * eta - 3 * eta ^ (2 : Nat)) / (1 - eta) ^ (2 : Nat)

namespace JZG

/-- Temperature-dependent polynomial coefficients, Tables 5 and 10 of JZG. -/
def polynomialCoefficients [OfScientific α] [Add α] [Mul α] [Div α] [Neg α]
    [HPow α Nat α] (sqrt : α → α) (temperature : α) : List α :=
  let t := temperature
  let t2 := t ^ (2 : Nat)
  [ 0.8623085097507421 * t + 2.976218765822098 * sqrt t + (-8.402230115796038)
      + 0.1054136629203555 / t + (-0.8564583828174598) / t2
  , 1.582759470107601 * t + 0.7639421948305453 + 1.753173414312048 / t
      + 2798.291772190376 / t2
  , (-0.048394220260857657) * t + 0.9963265197721935 + (-36.98000291272493) / t
  , 20.84012299434647
  , 83.05402124717285 / t + (-957.4799715203068) / t2
  , (-147.7746229234994) / t
  , 63.98607852471505 / t + 16.03993673294834 / t2
  , 68.05916615864377 / t2 ]

/-- Temperature-dependent damped coefficients, Tables 6 and 10 of JZG. -/
def dampedCoefficients [OfScientific α] [Add α] [Div α] [Neg α]
    [HPow α Nat α] (temperature : α) : List α :=
  let t2 := temperature ^ (2 : Nat)
  let t3 := temperature ^ (3 : Nat)
  let t4 := temperature ^ (4 : Nat)
  [ (-2791.293578795945) / t2 + (-6.245128304568454) / t3
  , (-8116.836104958410) / t2 + 14.88735559561229 / t4
  , (-10593.46754655084) / t2 + (-113.1607632802822) / t3
  , (-8867.771540418822) / t2 + (-39.86982844450543) / t4
  , (-4689.270299917261) / t2 + 259.3535277438717 / t3
  , (-2694.523589434903) / t2 + (-721.8487631550215) / t3 + 172.1802063863269 / t4 ]

/-- Sum coefficients against powers starting at `power` and spaced by `step`. -/
def densitySeries [OfNat α 0] [Add α] [Mul α] [HPow α Nat α]
    (density : α) (step : Nat) : List α → Nat → α
  | [], _ => 0
  | a :: rest, power => a * density ^ power + densitySeries density step rest (power + step)

/-- JZG damping factor with the fitted constant gamma = 3. -/
def damping [OfNat α 3] [Neg α] [Mul α] [HPow α Nat α]
    (exp : α → α) (density : α) : α :=
  exp (-(3 * density ^ (2 : Nat)))

/-- JZG residual pressure in reduced units. -/
def residualPressureFromCoefficients [OfNat α 0] [Add α] [Mul α] [HPow α Nat α]
    (density damp : α) (a b : List α) : α :=
  densitySeries density 1 a 2 + damp * densitySeries density 2 b 3

/-- JZG pressure in reduced units, with the ideal contribution included. -/
def pressureFromCoefficients [OfNat α 0] [Add α] [Mul α] [HPow α Nat α]
    (temperature density damp : α) (a b : List α) : α :=
  density * temperature + residualPressureFromCoefficients density damp a b

/-- JZG reduced residual Helmholtz energy in units of epsilon, polynomial part.
    In the model the first exponent is 1. -/
def polynomialEnergy [OfNat α 0] [Add α] [Mul α] [Div α] [HPow α Nat α]
    (fromNat : Nat → α) (density : α) : List α → Nat → α
  | [], _ => 0
  | a :: rest, power =>
    a / fromNat power * density ^ power + polynomialEnergy fromNat density rest (power + 1)

/-- JZG Table 7 density integrals. Index zero corresponds to G_1. -/
def gaussianMoment [OfNat α 1] [OfNat α 2] [OfNat α 6] [Mul α] [Sub α] [Div α]
    [HPow α Nat α] (fromNat : Nat → α) (density damp : α) : Nat → α
  | 0 => (1 - damp) / 6
  | n + 1 =>
    (2 * fromNat (n + 1) * gaussianMoment fromNat density damp n
      - damp * density ^ (2 * (n + 1))) / 6

/-- Exponentially damped part of the JZG residual energy. -/
def dampedEnergy [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 6] [Add α] [Mul α]
    [Sub α] [Div α] [HPow α Nat α]
    (fromNat : Nat → α) (density damp : α) : List α → Nat → α
  | [], _ => 0
  | b :: rest, index =>
    b * gaussianMoment fromNat density damp index
      + dampedEnergy fromNat density damp rest (index + 1)

end JZG

namespace SoftSAFT

/-- Residual Helmholtz energy per molecule, in units of k_B T. -/
def alphaFromParts [Mul α] [Add α] (segments monomerAlpha chainAlpha : α) : α :=
  segments * monomerAlpha + chainAlpha

/-- Molecular ideal pressure plus the reference and chain residual pressures. -/
def pressureFromParts [Mul α] [Add α]
    (temperature molecularDensity referencePressure chainPressure : α) : α :=
  molecularDensity * temperature + referencePressure + chainPressure

end SoftSAFT
end LeanSAFT
