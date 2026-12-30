import CoreVLE

namespace Certified
open LeanSAFT.Coexistence

structure Window where
  lo : ℚ
  hi : ℚ
  deriving Repr
def Window.box (w : Window) := span w.lo w.hi
noncomputable def Window.set (w : Window) := Set.Icc (w.lo:ℝ) (w.hi:ℝ)

def increasing (a : E) (t : ℚ) (w : Window) : Bool :=
  let p := pressure a t
  (a.good w.box && p.good w.box) && pos (p.D.box w.box E.noneH)

def covers (p : E) (w u : Window) : Bool :=
  below (p.box (Q w.lo) E.noneH) (Q u.lo) && below (Q u.hi) (p.box (Q w.hi) E.noneH)

theorem covers_ok {p : E} {w u : Window} (h : covers p w u = true) :
    p.val w.lo ≤ (u.lo:ℝ) ∧ (u.hi:ℝ) ≤ p.val w.hi := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(below_ok (E.enclosed (qmem _) _ p) (qmem _) hl).le,
    (below_ok (qmem _) (E.enclosed (qmem _) _ p) hu).le⟩

def authentic (a : E) (t : ℚ) (w u : Window) :=
  (decide (0 < w.lo ∧ w.lo ≤ w.hi) && increasing a t w) && covers (pressure a t) w u

theorem certify {a : E} {t : ℚ} {w u : Window} (ht : 0 < (t:ℝ))
    (h : authentic a t w u = true) :
    Branch (pressure a t).val u.lo u.hi w.lo w.hi ∧
    GibbsDerivativeOn t (pressure a t).val a.val w.lo w.hi := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hg,hs⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp hg
  have hw : 0 < (w.lo:ℝ) ∧ (w.lo:ℝ) ≤ w.hi := by
    exact_mod_cast (of_decide_eq_true h3 : 0 < w.lo ∧ w.lo ≤ w.hi)
  obtain ⟨hl,hu⟩ := covers_ok h2
  have hd (z : ℝ) (hz : z ∈ w.set) :=
    E.rate (i := w.box) (span_ok hz) (pressure a t) hp
  have hc : ContinuousOn (pressure a t).val w.set :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  constructor
  · refine ⟨hw.1, hw.2, hc, strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_, hl,hu⟩
    intro z hz
    rw [(hd z (interior_subset hz)).deriv]
    exact pos_ok (E.enclosed (i := w.box) (span_ok (interior_subset hz)) _ _) hs
  · intro q z hz
    have hz0 := hw.1.trans_le hz.1
    have hA := E.rate (i := w.box) (span_ok hz) a ha
    have hq := (hasDerivAt_const z q).fun_div ((hasDerivAt_id' z).const_mul (t:ℝ))
      (mul_pos ht hz0).ne'
    have he : ((pressure a t).val z - q) / ((t:ℝ)*z^2) =
        a.D.val z + (0*((t:ℝ)*z) - q*((t:ℝ)*1))/((t:ℝ)*z)^2 := by
      change ((t:ℝ)*(z*z)*a.D.val z-q)/_ = _
      field_simp
      ring
    rw [he]
    exact hA.fun_add hq

structure Witness where
  w : Window
  densityLog : ℚ × ℚ
  contactLog : ℚ × ℚ
  siteLog : ℚ × ℚ
  deriving Repr
def Witness.hints (b : Witness) : E.Hints
  | 0 => b.densityLog
  | 1 => b.contactLog
  | _ => b.siteLog

def Witness.check (b : Witness) (p : E) (w : Window) (q : ℚ) :=
  decide (w.lo ≤ b.w.lo ∧ b.w.lo ≤ b.w.hi ∧ b.w.hi ≤ w.hi) && covers p b.w ⟨q,q⟩

def Witness.gbox (b : Witness) (a : E) (t q : ℚ) :=
  (a.box b.w.box b.hints).add
    ((Q q).mul (LeanSAFT.PressureInterval.reciprocalBounds ((Q t).mul b.w.box)))

theorem Witness.enclosed {a : E} {t q : ℚ} {w u : Window} (b : Witness)
    (h : Branch (pressure a t).val u.lo u.hi w.lo w.hi)
    (hq : (q:ℝ) ∈ u.set) (hb : b.check (pressure a t) w q = true) :
    h.gibbs t a.val q ∈ b.gbox a t q := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hb
  have hw : (w.lo:ℝ) ≤ b.w.lo ∧ (b.w.lo:ℝ) ≤ b.w.hi ∧ (b.w.hi:ℝ) ≤ w.hi := by
    exact_mod_cast (of_decide_eq_true h1 : w.lo ≤ b.w.lo ∧ b.w.lo ≤ b.w.hi ∧ b.w.hi ≤ w.hi)
  obtain ⟨hl,hr⟩ := covers_ok h2
  obtain ⟨hd,hp⟩ := h.density_spec hq
  have hm := h.strictMonoOn
  have hin : h.density q ∈ b.w.set := by
    constructor
    · by_contra! hlt
      exact (hm hd ⟨hw.1,hw.2.1.trans hw.2.2⟩ hlt).not_ge (by rw [hp]; exact hl)
    · by_contra! hlt
      exact (hm ⟨hw.1.trans hw.2.1, hw.2.2⟩ hd hlt).not_ge (by rw [hp]; exact hr)
  have hi : h.density q ∈ b.w.box := span_ok hin
  unfold Branch.gibbs potential
  rw [div_eq_mul_inv]
  exact Inclusion.IntervalDyadicReal.add_mem (E.enclosed hi b.hints a)
    (Inclusion.IntervalDyadicReal.mul_mem (qmem q)
      (LeanSAFT.PressureInterval.positiveReciprocal_mem
        (Inclusion.IntervalDyadicReal.mul_mem (qmem t) hi)))

end Certified
