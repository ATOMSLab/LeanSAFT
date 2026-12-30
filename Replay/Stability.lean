import Global
import Regions
namespace Certified

theorem unpack {a b c d e f g h : Bool} (ok : [a,b,c,d,e,f,g,h].all id = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true ∧ h = true := by
  simpa only [List.all_cons,List.all_nil,id_eq,Bool.and_eq_true_iff,and_true] using ok

theorem viaScan {a : E} {q l u : ℚ} {b : Bool} (ok : scan a q b l u = true) :
    checkSign a q b l u = true := (scan_eq a q b l u).symm.trans ok

theorem checkedGlobal {r y : E} {t cap d : ℚ} {v l p : Window} {b l0 v1 l1 mid : Witness}
    (h : passes (full r) t v l p b l0 v1 l1 = true)
    (ok : coreCheck (full r) t v l p b mid cap d = true)
    (tail : Tail (full r) y d) : Stable (full r) y t v l p := by
  unfold coreCheck at ok
  obtain ⟨bounds,ub,lb,hd,s₁,s₂,s₃,s₄⟩ := unpack ok
  exact stability (cap := cap) (mid := mid) h (of_decide_eq_true bounds) ub lb hd
    (viaScan s₁) (viaScan s₂) (viaScan s₃) (viaScan s₄) tail

def Butane.packing := eta 2.3316 3.7086 222.88 320 0.12374899484883
def Ethanol.packing := eta 2.3827 3.1771 198.24 310.5 0.14728845753419

open Butane in
theorem butane_global : Stable butane packing t v l p :=
  checkedGlobal (r := residualPart butane) (y := packing) (t := t) (v := v) (l := l) (p := p)
    (b := v0) (l0 := l0) (v1 := Butane.v1) (l1 := l1) (mid := mid) (cap := 6.2) (d := 26600)
    butane_checked butane_core (tail_ok butane_top)
open Ethanol in
theorem ethanol_global : Stable ethanol packing t v l p :=
  checkedGlobal (r := residualPart ethanol) (y := packing) (t := t) (v := v) (l := l) (p := p)
    (b := v0) (l0 := l0) (v1 := Ethanol.v1) (l1 := l1) (mid := mid) (cap := 4) (d := 41700)
    ethanol_checked ethanol_core (tail_ok ethanol_top)

#print axioms tail_ok
#print axioms checkedGlobal
#print axioms butane_global
#print axioms ethanol_global
end Certified
