module

public import LeanSAFT.ChainEvaluation

@[expose] public section

namespace LeanSAFT.Association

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

/-- Density-independent factor at fixed temperature. The two ratios are
    association energy divided by segment energy and bonding volume divided by sigma³. -/
def couplingScale [OfNat α 1] [OfNat α 4] [Mul α] [Sub α] [Div α]
    (exp : α → α) (pi temperature energyRatio volumeRatio : α) : α :=
  4 * pi * volumeRatio * (exp (energyRatio / temperature) - 1)

def couplingFromIntegral [Mul α] (scale r integral : α) : α :=
  scale * r * integral

def couplingSlopeFromIntegral [Add α] [Mul α] (scale m r integral integralSlope : α) : α :=
  scale * (integral + r * m * integralSlope)

/-- Stable positive solution for a pure fluid with one site of each type and only cross-bonding. -/
def siteFraction [OfNat α 1] [OfNat α 2] [OfNat α 4] [Add α] [Mul α] [Div α]
    (sqrt : α → α) (k : α) : α :=
  2 / (1 + sqrt (1 + 4 * k))

def alphaFromSiteFraction [OfNat α 1] [OfNat α 2] [Add α] [Sub α] [Mul α]
    (log : α → α) (x : α) : α :=
  2 * log x - x + 1

/-- Density slope after using the mass-action balance. -/
def alphaSlopeFromCoupling [Mul α] [Neg α] [HPow α Nat α] (x kSlope : α) : α :=
  -(x ^ (2 : Nat) * kSlope)

def pressureFromAlphaSlope [Mul α] [HPow α Nat α] (temperature r slope : α) : α :=
  temperature * r ^ (2 : Nat) * slope

end LeanSAFT.Association
