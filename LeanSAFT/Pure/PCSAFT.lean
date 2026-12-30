module

public import LeanSAFT.Pure.Common

/-!
# Pure PC-SAFT

Gross–Sadowski hard chain and dispersion, with optional two-site association.
Coefficient precision follows the Julia reference in pcsaft.jl. Use the
dimensionless bonding volume κ here. The soft-SAFT volume is in Å³.
-/

@[expose] public section

namespace LeanSAFT.Pure.PC

variable {α : Type} [RationalLike α]

def diameter (exp : α → α) (s e T : α) :=
  s * (1 - 3/25 * exp (-(3*e/T)))

def packing (pi m den d : α) := pi/6 * den * m * d^(3 : Nat)
def contact (y : α) := (1-y/2) / (1-y)^(3 : Nat)
def spheres (m y : α) := m * ((4*y-3*y^(2 : Nat)) / (1-y)^(2 : Nat))
def chain (log : α → α) (m y : α) := (1-m)*log (contact y)
def hard (log : α → α) (m y : α) := spheres m y + chain log m y

def corrA (y : α) := y*(8-2*y)/(1-y)^(4 : Nat)
def corrB (y : α) :=
  y*(20-y*(27-y*(12-2*y))) / ((1-y)*(2-y))^(2 : Nat)
def denom (m y : α) := 1 + m*corrA y + (1-m)*corrB y
def correction (m y : α) := 1/denom m y

def poly (y : α) : List α → α
  | [] => 0
  | a :: rest => a + y * poly y rest

def coeffs (m : α) (a b d : List α) :=
  (a.zip (b.zip d)).map fun (a0,a1,a2) =>
    a0 + ((m-1)/m)*(a1+((m-2)/m)*a2)

def A0 : List α := [0.91056314451539, 0.63612814494991, 2.68613478913903,
    -26.5473624914884, 97.7592087835073, -159.591540865600,
    91.2977740839123]
def A1 : List α := [-0.30840169182720, 0.18605311591713, -2.50300472586548,
    21.4197936296668, -65.2558853303492, 83.3186804808856,
    -33.7469229297323]
def A2 : List α := [-0.09061483509767, 0.45278428063920, 0.59627007280101,
    -1.72418291311787, -4.13021125311661, 13.7766318697211,
    -8.67284703679646]
def B0 : List α := [0.72409469413165, 2.23827918609380, -4.00258494846342,
    -21.00357681484648, 26.8556413626615, 206.5513384066188,
    -355.60235612207947]
def B1 : List α := [-0.57554980753450, 0.69950955214436, 3.89256733895307,
    -17.21547164777212, 192.6722644652495, -161.8264616487648,
    -165.2076934555607]
def B2 : List α := [0.09768831158356, -0.25575749816100, -9.15585615297321,
    20.64207597439724, -38.80443005206285, 93.6267740770146,
    -29.66690558514725]

def coeffI (m : α) := coeffs m A0 A1 A2
def coeffJ (m : α) := coeffs m B0 B1 B2

def dispersion (pi m s e T den y : α) (a b : List α) :=
  -(pi * den * m * m * s^(3 : Nat) * (e/T) *
    (2*poly y a + m*correction m y*(e/T)*poly y b))

def residual (exp log : α → α) (pi scale m s e T c : α) :=
  let den := c*scale
  let y := packing pi m den (diameter exp s e T)
  hard log m y + dispersion pi m s e T den y (coeffI m) (coeffJ m)


end LeanSAFT.Pure.PC

namespace LeanSAFT.Pure.PC

open ScalarLike

variable {α : Type} [ScalarLike α]

def bond (m σ ε εAB κ T c : α) :=
  let y := packing pi m (c * numberScale) (diameter exp σ ε T)
  c * numberScale * (κ * σ^3) * (exp (εAB/T) - 1) * contact y

/-- Residual Helmholtz energy per molecule in units of kT. Set κ = 0 for no association. -/
def alpha (m σ ε εAB κ T c : α) :=
  residual exp log pi numberScale m σ ε T c + association (bond m σ ε εAB κ T c)

end LeanSAFT.Pure.PC
