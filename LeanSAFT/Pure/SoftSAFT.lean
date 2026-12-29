module

public import LeanSAFT.Pure.Common

/-!
# Pure soft-SAFT

Johnson–Zollweg–Gubbins LJ monomer, Johnson–Müller–Gubbins contact
and Blas–Vega 2B association. The raw contact must be positive.
Volumes for the bonding integral use Å³, without a second σ³ factor.
-/

@[expose] public section

namespace LeanSAFT.Pure.Soft

variable {α : Type}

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


open ScalarLike
variable {α : Type} [ScalarLike α]

def monomer (t s : α) :=
  (polynomialEnergy Nat.cast s (polynomialCoefficients sqrt t) 1 +
    dampedEnergy Nat.cast s (damping exp s) (dampedCoefficients t) 0) / t

def monomerSlope (t s : α) :=
  (densitySeries s 1 (polynomialCoefficients sqrt t) 0 +
    damping exp s * densitySeries s 2 (dampedCoefficients t) 1) / t

end JZG

namespace Chain

/-- Johnson–Müller–Gubbins contact fit, in the coefficient convention used by
IsmailThermoEngine. Rows run over segment-density powers 1 to 5. Within a
row the powers of inverse reduced temperature run from 0 to 4. -/
def contactCoefficients [OfScientific α] [OfNat α 0] [Add α] [Mul α] [Neg α]
    [HPow α Nat α] (inverseTemperature : α) : List α :=
  let rows : List (List α) :=
    [ [0.49304346593882, 2.1528349894745, -15.955682329017, 24.035999666294, -8.6437958513990]
    , [-0.47031983115362, 1.1471647487376, 37.889828024211, -84.667121491179, 39.643914108411]
    , [5.0325486243620, -25.915399226419, -18.862251310090, 107.63707381726, -66.602649735720]
    , [-7.3633150434385, 51.553565337453, -40.519369256098, -38.796692647218, 44.605139198378]
    , [2.9043607296043, -24.478812869291, 31.500186765040, -5.3368920371407, -9.5183440180133] ]
  rows.map fun row => JZG.densitySeries inverseTemperature 1 row 0

/-- Differentiate a density series whose first power is `power + 1`. -/
def differentiatedCoefficients [Mul α] (fromNat : Nat → α) : List α → Nat → List α
  | [], _ => []
  | a :: rest, power =>
    (a * fromNat (power + 1)) :: differentiatedCoefficients fromNat rest (power + 1)

/-- Raw LJ contact correlation evaluated at reduced **segment** density. -/
def contactFromCoefficients [OfNat α 0] [OfNat α 1] [Add α] [Mul α] [HPow α Nat α]
    (coefficients : List α) (segmentDensity : α) : α :=
  1 + JZG.densitySeries segmentDensity 1 coefficients 1

def contactDerivative [OfNat α 0] [Add α] [Mul α] [HPow α Nat α]
    (fromNat : Nat → α) (coefficients : List α) (segmentDensity : α) : α :=
  JZG.densitySeries segmentDensity 1 (differentiatedCoefficients fromNat coefficients 0) 0


end Chain

/-- Blas–Vega association integral coefficients from IsmailThermoEngine.
    The rows are powers of reduced segment density and the columns are powers of T*. -/
def bondingCoefficients [OfScientific α] [OfNat α 0] [Add α] [Mul α] [Neg α]
    [HPow α Nat α] (temperature : α) : List α :=
  let rows : List (List α) :=
    [ [-0.03915181, 0.08450471, 0.06889053, -0.01034279, 0.0005728662]
    , [-0.5915018, 0.9838141, -0.4862279, 0.1029708, -0.006919154]
    , [1.908368, -3.415721, 2.124052, -0.4298159, 0.02798384]
    , [-0.7957312, 0.7187330, -0.9678804, 0.2431675, -0.01644710]
    , [-0.9399577, 2.314054, -0.4877045, 0.03932058, -0.001600850] ]
  rows.map fun row => JZG.densitySeries temperature 1 row 0

def integralFromCoefficients [OfNat α 0] [OfNat α 38400] [Add α] [Mul α] [Div α]
    [HPow α Nat α] (coefficients : List α) (s : α) : α :=
  JZG.densitySeries s 1 coefficients 0 / 38400

/-- The derivative of the bonding integral with respect to segment density. -/
def integralSlopeFromCoefficients [OfNat α 0] [OfNat α 38400] [Add α] [Mul α] [Div α]
    [HPow α Nat α] (fromNat : Nat → α) (coefficients : List α) (s : α) : α :=
  Chain.contactDerivative fromNat coefficients.tail s / 38400


open ScalarLike Chain
variable {α : Type} [ScalarLike α]

def contact (t s : α) := contactFromCoefficients (contactCoefficients (1 / t)) s
def contactSlope (t s : α) := contactDerivative Nat.cast (contactCoefficients (1 / t)) s
def integral (t s : α) := integralFromCoefficients (bondingCoefficients t) s
def integralSlope (t s : α) := integralSlopeFromCoefficients Nat.cast (bondingCoefficients t) s

/-- q converts molar density to reduced segment density. w includes the 4π factor. -/
def q (m σ : α) := numberScale * σ^3 * m
def w (εAB volume T : α) := numberScale * 4 * pi * volume * (exp (εAB / T) - 1)
def bond (t q' w' c : α) := w' * c * integral t (q' * c)

def energy (m t q' w' c : α) :=
  let s := q' * c
  m * JZG.monomer t s + (1 - m) * log (contact t s) + association (bond t q' w' c)

def slope (m t q' w' c : α) :=
  let s := q' * c
  let x := siteFraction sqrt (bond t q' w' c)
  let dk := w' * integral t s + w' * c * (integralSlope t s * q')
  m * (JZG.monomerSlope t s * q') +
    (1 - m) * (contactSlope t s * q' / contact t s) + -(x^2) * dk

def alpha (m σ ε εAB volume T c : α) :=
  energy m (T/ε) (q m σ) (w εAB volume T) c

def pressure (m σ ε εAB volume T c : α) :=
  TH02.Formula.p gasConstant T c (slope m (T/ε) (q m σ) (w εAB volume T) c)

end LeanSAFT.Pure.Soft
