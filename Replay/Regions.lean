import Sides
import Optimized
namespace Certified

def coreCheck (a : E) (t : ℚ) (v l p : Window) (b mid : Witness) (cap d : ℚ) :=
  let r := residualPart a
  let f := reducedP r t
  [decide (0 < p.lo ∧ v.hi ≤ mid.w.lo ∧ mid.w.lo ≤ mid.w.hi ∧ mid.w.hi ≤ l.lo ∧
    l.hi ≤ d ∧ b.w.lo ≤ b.w.hi ∧ v.lo ≤ b.w.lo ∧ b.w.lo ≤ v.hi ∧ cap ≤ 10),
    below (b.gbox a t p.hi) (Q cap), below (Q cap) (mid.gbox a t p.lo),
    splitCheck (ready r) 15 0 d,
    scan f p.lo true 0 v.lo,
    scan f p.hi false v.hi mid.w.lo,
    scan f p.lo true mid.w.hi l.lo,
    scan f p.hi false l.hi d].all id

def Butane.mid : Witness := ⟨⟨2250,2310⟩,(7.70,7.76),(0.20,0.23),(-0.01,0.01)⟩
def Ethanol.mid : Witness := ⟨⟨1190,1220⟩,(7.07,7.12),(0.06,0.08),(-1,-0.9)⟩

open Butane in
theorem butane_core : coreCheck butane t v l p v0 mid 6.2 26600 = true := by native_decide
open Ethanol in
theorem ethanol_core : coreCheck ethanol t v l p v0 mid 4 41700 = true := by native_decide
end Certified
