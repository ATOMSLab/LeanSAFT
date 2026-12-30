module

public import LeanSAFT.Pure.Common

/-!
# Density differentiation for pure-fluid execution

A first-order dual number carries the residual and its molar density slope.
The comparison operations inspect the value. Branch choices must stay fixed
along the density direction. The Mie diameter only depends on temperature
and parameters. This is an execution check, not a floating-point enclosure.
-/

@[expose] public section

namespace LeanSAFT.Execution

structure Tangent where
  v : Float
  dc : Float := 0
  deriving Inhabited, Repr

namespace Tangent

def const (x : Float) : Tangent := ⟨x,0⟩
instance : OfNat Tangent 0 := ⟨const 0⟩
instance : OfNat Tangent 1 := ⟨const 1⟩
instance : OfScientific Tangent := ⟨fun m s e => const (OfScientific.ofScientific m s e)⟩
instance : Neg Tangent := ⟨fun x => ⟨-x.v, -x.dc⟩⟩
instance : Add Tangent := ⟨fun x y => ⟨x.v+y.v, x.dc+y.dc⟩⟩
instance : Sub Tangent := ⟨fun x y => x + (-y)⟩
instance : Mul Tangent := ⟨fun x y => ⟨x.v*y.v, x.dc*y.v + x.v*y.dc⟩⟩
instance : Div Tangent := ⟨fun x y => ⟨x.v/y.v, (x.dc - x.v/y.v*y.dc)/y.v⟩⟩
instance : LT Tangent := ⟨fun x y => x.v < y.v⟩
instance : LE Tangent := ⟨fun x y => x.v ≤ y.v⟩
instance : DecidableRel (α := Tangent) (· < ·) := fun x y => inferInstanceAs (Decidable (x.v < y.v))
instance : DecidableRel (α := Tangent) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x.v ≤ y.v))
instance : BEq Tangent := ⟨fun x y => x.v == y.v⟩
instance : Max Tangent := ⟨fun x y => if x < y then y else x⟩
instance : Min Tangent := ⟨fun x y => if x < y then x else y⟩

def npow (x : Tangent) : Nat → Tangent
  | 0 => 1
  | n + 1 => npow x n * x

instance : ScalarLike Tangent where
  natCastK := ⟨fun n => const (Float.ofNat n)⟩
  powNatK := ⟨npow⟩
  intCastK := ⟨fun n => const (Float.ofInt n)⟩
  ratCastK := ⟨fun r => const (Rat.toFloat r)⟩
  abs x := if x.v < 0 then -x else x
  isFinite x := x.v.isFinite && x.dc.isFinite
  sqrt x := ⟨x.v.sqrt, x.dc/(2*x.v.sqrt)⟩
  cbrt x := ⟨x.v.cbrt, x.dc/(3*x.v.cbrt*x.v.cbrt)⟩
  exp x := ⟨x.v.exp, x.v.exp*x.dc⟩
  log x := ⟨x.v.log, x.dc/x.v⟩
  rpow x y :=
    let p := x.v.pow y.v
    ⟨p, p*(y.dc*x.v.log + y.v*x.dc/x.v)⟩
  cos x := ⟨x.v.cos, -x.v.sin*x.dc⟩
  arccos x := ⟨x.v.acos, -x.dc/(1-x.v*x.v).sqrt⟩
  pi := const 3.141592653589793

/-- Temperature in K, density in mol/m³ and pressure in Pa. -/
def pressure (a : Tangent) (T c : Float) :=
  TH02.Formula.p Pure.gasConstant T c a.dc

end Tangent
end LeanSAFT.Execution
