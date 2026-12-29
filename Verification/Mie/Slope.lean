import Verification.Mie.Cases
import Verification.Mie.Branches

/-! Centered enclosures keep the cancellations in the pressure and Gibbs
potential. Use a secant bound on closed intervals so endpoint derivatives
of an arbitrarily extended pressure are never required. -/
namespace MieCheck
open Set
namespace I
def sub (x y : I) := x.add y.neg
theorem Mem.sub {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x-y) := by simpa only [I.sub,sub_eq_add_neg] using hx.add hy.neg
noncomputable def set (x : I) := Icc (x.lo:ℝ) (x.hi:ℝ)
def var (x : I) : J := ⟨x,pt 1⟩
theorem variable_ok {x : I} {a : ℝ} (h : x.Mem a) :
    x.var.Tracks (fun z => z) a :=
  ⟨h,1,by simpa [var] using mem_pt 1,hasDerivAt_id' _⟩
theorem pos {x : I} {a : ℝ} (h : x.Mem a) (hp : 0 < x.lo) : 0 < a :=
  lt_of_lt_of_le (by exact_mod_cast hp) h.1
end I

structure Slope (x s : I) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f x.set
  sec : ∀ a b, x.Mem a → x.Mem b → a ≠ b →
    ∃ v : ℝ, s.Mem v ∧ f b - f a = v * (b-a)

namespace Slope
variable {x s : I} {f g : ℝ → ℝ}
theorem make (h : ∀ t, x.Mem t → f t = g t ∧
    ∃ v, s.Mem v ∧ HasDerivAt g v t) : Slope x s f := by
  have ct : ContinuousOn g x.set := by
    intro t ht
    obtain ⟨_,_,dh⟩ := (h t ht).2
    exact dh.continuousAt.continuousWithinAt
  have aux (a b : ℝ) (ha : x.Mem a) (hb : x.Mem b) (lt : a < b) :
      ∃ v, s.Mem v ∧ f b - f a = v * (b-a) := by
    have sub : Icc a b ⊆ x.set := Icc_subset_Icc ha.1 hb.2
    have diff : ∀ t ∈ Ioo a b, HasDerivAt g (deriv g t) t := by
      intro t ht
      obtain ⟨_,_,dh⟩ := (h t (sub (Ioo_subset_Icc_self ht))).2
      rwa [dh.deriv]
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) lt (ct.mono sub) diff
    obtain ⟨v,hv,dh⟩ := (h t (sub (Ioo_subset_Icc_self ht))).2
    rw [dh.deriv] at eq
    rw [(h a ha).1,(h b hb).1]
    exact ⟨v,hv,((eq_div_iff (sub_pos.mpr lt).ne').mp eq).symm⟩
  refine ⟨ct.congr (fun t ht => (h t ht).1),?_⟩
  intro a b ha hb ne
  rcases ne.lt_or_gt with hlt | hgt
  · exact aux a b ha hb hlt
  obtain ⟨v,hv,eq⟩ := aux b a hb ha hgt
  exact ⟨v,hv,by rw [← neg_sub a b,mul_neg,← eq,neg_sub]⟩

theorem mono (h : Slope x s f) (hp : 0 < s.lo) : StrictMonoOn f x.set := by
  intro a ha b hb lt
  obtain ⟨v,hv,eq⟩ := h.sec a b ha hb lt.ne
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (I.pos hv hp) (sub_pos.mpr lt)

def shift (base slope z : I) (a : ℚ) := base.add (slope.mul (z.sub (I.pt a)))

theorem move (h : Slope x s f) {a : ℚ} {b : ℝ} {base z : I}
    (ha : x.Mem a) (hb : x.Mem b) (h₀ : base.Mem (f a)) (hz : z.Mem b)
    (hs : s.lo ≤ s.hi) : (shift base s z a).Mem (f b) := by
  have aux (v : ℝ) (hv : s.Mem v) (eq : f b - f a = v * (b-a)) : (shift base s z a).Mem (f b) := by
    have m := h₀.add (hv.mul (hz.sub (I.mem_pt a)))
    rwa [← eq,show f a + (f b - f a) = f b by ring] at m
  by_cases ne : (a:ℝ) = b
  · exact aux s.lo ⟨le_rfl,by exact_mod_cast hs⟩ (by rw [ne];ring)
  obtain ⟨v,hv,eq⟩ := h.sec _ _ ha hb ne
  exact aux v hv eq
end Slope

namespace Fluid
open Coexistence
def rt (f : Fluid) := R * f.bh.T
noncomputable def P (f : Fluid) (d c : ℝ) :=
  c * (f.rt:ℝ) * (1 + c * deriv (f.residual d) c)
noncomputable def A (f : Fluid) (d c : ℝ) := Real.log c + f.residual d c

theorem P_eq (f : Fluid) (d : ℝ) (c : ℚ) : f.P d c = f.pressure c d := by
  simp only [P,rt,pressure,LeanSAFT.TH02.Formula.p,LeanSAFT.TH02.Formula.z,Rat.cast_mul,R_eq]
  ring

def jet (f : Fluid) (u : Inputs) :=
  Raw.evaluate u f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T

def pj (f : Fluid) (u : Inputs) :=
  (u.c.mul (J.const (I.pt f.rt))).mul
    ((J.const (I.pt 1)).add (u.c.mul (f.jet u).b))

variable {f : Fluid} {u : Inputs}
theorem along (ok : (f.jet u).ok) {x : I} {D C : ℝ → ℝ}
    (path : ∀ t, x.Mem t → u.d.Tracks D t ∧ u.c.Tracks C t) :
    Slope x (f.pj u).t (fun t => f.P (D t) (C t)) ∧
    Slope x (f.jet u).a.t (fun t => f.residual (D t) (C t)) ∧
    ∀ t, x.Mem t → (f.pj u).v.Mem (f.P (D t) (C t)) ∧
      (f.jet u).a.v.Mem (f.residual (D t) (C t)) ∧
      DifferentiableAt ℝ (f.residual (D t)) (C t) := by
  let y := Check.evaluate u f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T
  have he : y.read = f.jet u := evaluation_eq ..
  rw [← he] at ok
  obtain ⟨g,hg⟩ := y.sound ok D C
  let p := fun t => C t * (f.rt:ℝ) * (1 + C t * g t)
  have aux (t : ℝ) (ht : x.Mem t) :
      f.P (D t) (C t) = p t ∧ (f.pj u).Tracks p t ∧
      (f.jet u).a.Tracks (fun z => f.residual (D z) (C z)) t ∧
      DifferentiableAt ℝ (f.residual (D t)) (C t) := by
    obtain ⟨hd,hc⟩ := path t ht
    obtain ⟨h,a,b⟩ := hg t hd hc
    change HasDerivAt (f.residual (D t)) (g t) (C t) at h
    refine ⟨by unfold P; rw [h.deriv],?_,by rw [← he]; exact a,h.differentiableAt⟩
    unfold pj
    rw [← he]
    have one : (J.const (I.pt 1)).Tracks (fun _ => 1) t :=
      J.fixed (by simpa using I.mem_pt 1)
    exact (hc.mul (J.fixed (I.mem_pt _))).mul (one.add (hc.mul b))
  refine ⟨Slope.make (g := p) (fun t ht => ⟨(aux t ht).1,(aux t ht).2.1.2⟩),
    Slope.make (g := fun t => f.residual (D t) (C t))
      (fun t ht => ⟨rfl,(aux t ht).2.2.1.2⟩),?_⟩
  intro t ht
  obtain ⟨e,a,b,h⟩ := aux t ht
  rw [e]
  exact ⟨a.1,b.1,h⟩

theorem potential_deriv {c d : ℝ} (hc : 0 < c) (ht : 0 < (f.rt:ℝ))
    (ha : DifferentiableAt ℝ (f.residual d) c) (q : ℝ) :
    HasDerivAt (potential f.rt (f.A d) q) ((f.P d c - q) / ((f.rt:ℝ) * c ^ 2)) c := by
  have h := ((Real.hasDerivAt_log hc.ne').fun_add ha.hasDerivAt).fun_add
    ((hasDerivAt_const c q).div ((hasDerivAt_id' c).const_mul (f.rt:ℝ)) (mul_pos ht hc).ne')
  convert h using 1 <;> first | rfl | (unfold P; field_simp; ring)
end Fluid
end MieCheck
