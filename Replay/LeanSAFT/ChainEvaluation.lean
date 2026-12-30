module

public import LeanSAFT.Evaluation

@[expose] public section

namespace LeanSAFT.Chain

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

/-- Chain Helmholtz contribution per molecule, divided by k_B T. -/
def alphaFromContact [OfNat α 1] [Sub α] [Mul α]
    (log : α → α) (segments contact : α) : α :=
  (1 - segments) * log contact

/-- Chain contribution to Z. The contact slope is with respect to segment density. -/
def compressibilityContribution [OfNat α 1] [Sub α] [Mul α] [Div α]
    (segments segmentDensity contact contactSlope : α) : α :=
  (1 - segments) * segmentDensity * contactSlope / contact

end LeanSAFT.Chain
