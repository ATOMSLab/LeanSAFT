import Certificates
namespace Certified
open Inclusion Inclusion.IntervalDyadicReal LeanSAFT.PressureInterval

/- Hoist constant interval computations (in particular exp enclosures) out of
the subdivision loop. This changes only evaluation order. -/
inductive Plan where
 | fixed (b : I)
 | vary (f : I → I)

def Plan.run (i : I) : Plan → I
 | .fixed b => b
 | .vary f => f i

def un (f : I → I) : Plan → Plan
 | .fixed b => .fixed (f b)
 | .vary g => .vary (fun i => f (g i))
def bin (f : I → I → I) : Plan → Plan → Plan
 | .fixed b,.fixed c => .fixed (f b c)
 | .fixed b,.vary g => .vary (fun i => f b (g i))
 | .vary g,.fixed c => .vary (fun i => f (g i) c)
 | .vary g,.vary k => .vary (fun i => f (g i) (k i))
theorem run_un (f : I → I) (i : I) (b : Plan) : (un f b).run i = f (b.run i) := by
  cases b <;> rfl
theorem run_bin (f : I → I → I) (i : I) (b c : Plan) :
    (bin f b c).run i = f (b.run i) (c.run i) := by
  cases b <;> cases c <;> rfl

def plan : E → Plan
 | .x => .vary id
 | .q r => .fixed (Q r)
 | .pi => .fixed pib
 | .ex q r => .fixed (narrow q r)
 | .add a b => bin Interval.add (plan a) (plan b)
 | .neg a => un Interval.neg (plan a)
 | .mul a b => bin Interval.mul (plan a) (plan b)
 | .inv a => un reciprocalBounds (plan a)
 | .ln _ a => un (fun v => logI v 0 0) (plan a)
 | .root a => un (monotoneBounds sqrtPoint) (plan a)
theorem plan_eq (i : I) (a : E) : (plan a).run i = a.box i E.noneH := by
  induction a <;> simp only [plan, E.box, run_un, run_bin, *] <;> rfl

def ready : E → I → Bool
 | .x | .q _ | .pi | .ex .. => fun _ => true
 | .add a b | .mul a b =>
     let l := ready a
     let r := ready b
     fun i => l i && r i
 | .neg a => ready a
 | .inv a | .ln _ a | .root a =>
     let l := ready a
     let r := plan a
     fun i => l i && pos (r.run i)
theorem ready_eq (i : I) (a : E) : ready a i = a.good i := by
  induction a <;> simp [ready, E.good, plan_eq, *]

def splitCheck (test : I → Bool) : Nat → ℚ → ℚ → Bool
 | 0,l,h => test (span l h)
 | n+1,l,h =>
    if test (span l h) then true else
    let m := (l+h)/2
    splitCheck test n l m && splitCheck test n m h

theorem split_ok {test : I → Bool} {n : Nat} {l h : ℚ} {x : ℝ}
    (pass : splitCheck test n l h = true) (hx : x ∈ Set.Icc (l:ℝ) (h:ℝ)) :
    ∃ i : I, x ∈ i ∧ test i = true := by
  induction n generalizing l h with
  | zero => exact ⟨_,span_ok hx,pass⟩
  | succ n ih =>
    rw [splitCheck] at pass
    split at pass
    next htest => exact ⟨_,span_ok hx,htest⟩
    next =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pass
      rcases le_total x (((l+h)/2:ℚ):ℝ) with hl | hr
      · exact ih a ⟨hx.1,hl⟩
      · exact ih b ⟨hr,hx.2⟩

def boundTest (a : E) (q : ℚ) (low : Bool) : I → Bool :=
  let f := plan a
  let b := Q q
  if low then fun i => below (f.run i) b else fun i => below b (f.run i)

def checkSign (a : E) (q : ℚ) (low : Bool) (l h : ℚ) (n : Nat := 42) :=
  splitCheck (boundTest a q low) n l h

theorem sign_ok {a : E} {q l h : ℚ} {low : Bool} {x : ℝ}
    (pass : checkSign a q low l h = true) (hx : x ∈ Set.Icc (l:ℝ) (h:ℝ)) :
    if low then a.val x < (q:ℝ) else (q:ℝ) < a.val x := by
  obtain ⟨i,hi,hb⟩ := split_ok pass hx
  have he := E.enclosed hi E.noneH a
  cases low <;> simp only [boundTest, plan_eq, Bool.false_eq_true, ite_true, ite_false] at hb ⊢
  · exact below_ok (qmem _) he hb
  · exact below_ok he (qmem _) hb

/-- Peel off the ideal logarithm. This avoids dividing by a density interval
containing zero. -/
def reducedP (r : E) (t : ℚ) : E := E.q t * E.x * (1 + E.x * r.D)

def residualPart : E → E
 | .add _ r => r
 | a => a

end Certified
