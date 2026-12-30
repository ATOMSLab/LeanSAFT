import PCFormula
import LeanSAFT.PressureInterval
import LeanSAFT.Coexistence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Certified
open Inclusion Inclusion.IntervalDyadicReal LeanSAFT.PressureInterval
abbrev I := Interval Dyadic
def Q (q : ℚ) := rat q 64
theorem qmem (q : ℚ) : (q : ℝ) ∈ Q q := ratCast_mem q 64

def hull (l u : I) : I := ⟨l.lb, u.ub⟩
theorem inHull {l u : I} {a b c : ℝ} (ha : a ∈ l) (hb : b ∈ u)
    (hl : a ≤ c) (hu : c ≤ b) : c ∈ hull l u :=
  ⟨ha.1.trans (WithBot.coe_le_coe.mpr hl), (WithTop.coe_le_coe.mpr hu).trans hb.2⟩

def below (a b : I) : Bool :=
  match a.ub, b.lb with
  | some x, some y => decide (x < y)
  | _, _ => false

theorem below_ok {a b : I} {x y : ℝ} (hx : x ∈ a) (hy : y ∈ b)
    (h : below a b = true) : x < y := by
  unfold below at h
  split at h
  next c d h1 h2 =>
    have hl := hx.2
    have hu := hy.1
    change (x : WithTop ℝ) ≤ a.ub.map Dyadic.toReal at hl
    change b.lb.map Dyadic.toReal ≤ (y : WithBot ℝ) at hu
    rw [h1] at hl
    rw [h2] at hu
    have hs : c.toReal < d.toReal := Dyadic.toReal_lt_toReal.mpr (of_decide_eq_true h)
    exact lt_of_le_of_lt (show x ≤ c.toReal from WithTop.coe_le_coe.mp hl)
      (hs.trans_le (show d.toReal ≤ y from WithBot.coe_le_coe.mp hu))
  · contradiction

def pos (a : I) := below (Q 0) a
theorem pos_ok {a : I} {x : ℝ} (hx : x ∈ a) (h : pos a = true) : 0 < x := by
  simpa using below_ok (qmem 0) hx h

def span (l u : ℚ) := hull (Q l) (Q u)
theorem span_ok {l u : ℚ} {x : ℝ} (h : x ∈ Set.Icc (l:ℝ) (u:ℝ)) :
    x ∈ span l u := inHull (qmem _) (qmem _) h.1 h.2

def pib := span 3.14159265358979 3.14159265358980
theorem pi_ok : Real.pi ∈ pib := by
  apply span_ok
  constructor
  · exact le_trans (by norm_num) Real.pi_gt_d20.le
  · exact le_trans Real.pi_lt_d20.le (by norm_num)

def expI (q : ℚ) := (monotoneBounds expPoint (Q (q/2))).pow 2
theorem exp_ok (q : ℚ) : Real.exp (q:ℝ) ∈ expI q := by
  have h := pow_mem 2 (exp_mem (qmem (q/2)))
  rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat,
    show (2:ℝ)*((q:ℝ)/2) = (q:ℝ) by ring] at h
  exact h

/-- Keep the small Taylor error, while avoiding growth of exact dyadic mantissas. -/
def rad (q : ℚ) := if q > 5 then (1/1000000 : ℚ) else (1/10000000000 : ℚ)
def narrow (q r : ℚ) :=
  if below (Q (r-(rad q))) (expI q) && below (expI q) (Q (r+(rad q)))
  then span (r-(rad q)) (r+(rad q)) else expI q
theorem narrow_ok (q r : ℚ) : Real.exp (q:ℝ) ∈ narrow q r := by
  unfold narrow
  split
  next h =>
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp h
    exact span_ok ⟨(below_ok (qmem _) (exp_ok q) l).le,(below_ok (exp_ok q) (qmem _) u).le⟩
  · exact exp_ok q

def logI (a : I) (l u : ℚ) : I :=
  if below (expI l) a && below a (expI u) then span l u else Interval.univ Dyadic
theorem log_ok {a : I} {x : ℝ} (hx : x ∈ a) (l u : ℚ) : Real.log x ∈ logI a l u := by
  unfold logI
  split
  next h =>
    obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
    have h1 := below_ok (exp_ok l) hx hl
    have h2 := below_ok hx (exp_ok u) hu
    have hp := (Real.exp_pos _).trans h1
    exact span_ok ⟨((Real.lt_log_iff_exp_lt hp).mpr h1).le, ((Real.log_lt_iff_lt_exp hp).mpr h2).le⟩
  · exact Interval.mem_map_univ Dyadic.toReal _

end Certified

namespace Certified
open LeanSAFT.PressureInterval Inclusion Inclusion.IntervalDyadicReal

/-- Isothermal scalar expressions. The second argument of ex is only a hint. -/
inductive E where
 | x
 | q (r : ℚ)
 | pi
 | ex (r hint : ℚ)
 | add (a b : E)
 | neg (a : E)
 | mul (a b : E)
 | inv (a : E)
 | ln (i : Nat) (a : E)
 | root (a : E)
deriving Inhabited

namespace E
abbrev Hints := Nat → ℚ × ℚ
def noneH : Hints := fun _ => (0,0)
noncomputable def val : E → ℝ → ℝ
 | x => fun z => z
 | q r => fun _ => r
 | pi => fun _ => Real.pi
 | ex r _ => fun _ => Real.exp r
 | add a b => fun z => a.val z + b.val z
 | neg a => fun z => -a.val z
 | mul a b => fun z => a.val z * b.val z
 | inv a => fun z => (a.val z)⁻¹
 | ln _ a => fun z => Real.log (a.val z)
 | root a => fun z => Real.sqrt (a.val z)

def box (i : I) (h : Hints) : E → I
 | x => i
 | q r => Q r
 | pi => pib
 | ex r hint => narrow r hint
 | add a b => (box i h a).add (box i h b)
 | neg a => (box i h a).neg
 | mul a b => (box i h a).mul (box i h b)
 | inv a => reciprocalBounds (box i h a)
 | ln k a => logI (box i h a) (h k).1 (h k).2
 | root a => monotoneBounds sqrtPoint (box i h a)

theorem enclosed {i : I} {z : ℝ} (hz : z ∈ i) (h : Hints) (a : E) :
    a.val z ∈ box i h a := by
  induction a with
  | x => exact hz
  | q r => exact qmem r
  | pi => exact pi_ok
  | ex r t => exact narrow_ok r t
  | add a b ha hb => exact add_mem ha hb
  | neg a ha => exact neg_mem ha
  | mul a b ha hb => exact mul_mem ha hb
  | inv a ha => exact positiveReciprocal_mem ha
  | ln k a ha => exact log_ok ha _ _
  | root a ha => exact sqrt_mem_interval ha

def good (i : I) : E → Bool
 | x | q _ | pi | ex .. => true
 | add a b | mul a b => good i a && good i b
 | neg a => good i a
 | inv a | ln _ a | root a => good i a && pos (box i noneH a)

def prodD (a b : E) := match a with
  | q r => if r = 0 then q 0 else mul a b
  | _ => mul a b
theorem prodD_val (a b : E) (z : ℝ) : (prodD a b).val z = a.val z * b.val z := by
  cases a <;> simp [prodD,val]
  split <;> simp_all [val]

def D : E → E
 | x => q 1
 | q _ | pi | ex .. => q 0
 | add a b => add a.D b.D
 | neg a => neg a.D
 | mul a b => add (prodD a.D b) (prodD b.D a)
 | inv a => mul (neg a.D) (inv (mul a a))
 | ln _ a => mul a.D (inv a)
 | root a => mul a.D (inv (mul (q 2) (root a)))

theorem rate {i : I} {z : ℝ} (hz : z ∈ i) (a : E) (ha : good i a = true) :
    HasDerivAt a.val (a.D.val z) z := by
  induction a with
  | x => simpa [val,D] using hasDerivAt_id' z
  | q r => simpa [val,D] using hasDerivAt_const z (r:ℝ)
  | pi => simpa [val,D] using hasDerivAt_const z Real.pi
  | ex r t => simpa [val,D] using hasDerivAt_const z (Real.exp (r:ℝ))
  | add a b h1 h2 =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ha
    exact (h1 l).fun_add (h2 r)
  | neg a h1 => exact (h1 ha).neg
  | mul a b h1 h2 =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ha
    simp only [D, val, prodD_val]
    rw [mul_comm (b.D.val z)]
    exact (h1 l).fun_mul (h2 r)
  | inv a h1 =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ha
    have hp := pos_ok (enclosed hz noneH a) r
    simpa only [D,val,div_eq_mul_inv,pow_two,Pi.inv_def] using (h1 l).inv hp.ne'
  | ln k a h1 =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ha
    have hp := pos_ok (enclosed hz noneH a) r
    simpa only [D,val,div_eq_mul_inv] using (h1 l).log hp.ne'
  | root a h1 =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ha
    have hp := pos_ok (enclosed hz noneH a) r
    simpa only [D,val,div_eq_mul_inv,Rat.cast_ofNat] using (h1 l).sqrt hp.ne'

end E
end Certified

namespace Certified
open LeanSAFT

instance (n : Nat) : OfNat E n := ⟨.q n⟩
instance : Add E := ⟨.add⟩
instance : Mul E := ⟨.mul⟩
instance : Neg E := ⟨.neg⟩
instance : Sub E := ⟨fun a b => a + -b⟩
instance : Div E := ⟨fun a b => a * .inv b⟩
def power (a : E) : Nat → E
  | 0 => 1
  | 1 => a
  | n+2 => a * power a (n+1)
instance : HPow E Nat E := ⟨power⟩

/-- Isothermal A/(RT), omitting the common density-independent ideal background.
Density is mol/m³. Decimal inputs are rational. Hints only accelerate verified
exp enclosures and have no effect on E.val. -/
def fluid (m s eps T eb kap dHint kHint : ℚ) : E :=
  let d := PC.diameter (fun _ => E.ex (-(3*eps/T)) dHint) (.q s) (.q eps) (.q T)
  let den := E.x * E.q (602214076/1000000000000000)
  let y := PC.packing E.pi (.q m) den d
  let hard := PC.hard (E.ln 1) (.q m) y
  let disp := PC.dispersion E.pi (.q m) (.q s) (.q eps) (.q T) den y
    ((PC.coeffI m).map E.q) ((PC.coeffJ m).map E.q)
  let K := den * E.q (kap*s^3) * (E.ex (eb/T) kHint - 1) * PC.contact y
  let X := 2 / (1 + E.root (1 + 4*K))
  let assoc := if kap = 0 then (0 : E) else 2 * E.ln 2 X - X + 1
  E.ln 0 E.x + (hard + disp + assoc)

def butane := fluid 2.3316 3.7086 222.88 320 0 0 0.12374899484883 1
def ethanol := fluid 2.3827 3.1771 198.24 310.5 2653.4 0.032384 0.14728845753419 5143.924860585666

def RT (T : ℚ) := 8.31446261815324 * T
def pressure (a : E) (t : ℚ) : E := E.q t * (E.x * E.x) * a.D

end Certified
