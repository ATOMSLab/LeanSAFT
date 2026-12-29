import Verification.Mie.Run
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pressure sensitivity over the entire diameter interval

At fixed temperature the BH diameter does not depend on molar density.
For residual r(d,c), p = cRT(1+c r_c) and p_d = c²RT r_cd.
The estimate uses the mixed partial on a closed interval. It is not
an extrapolation from point samples.
-/

namespace MieCheck
open LeanSAFT LeanSAFT.Pure Set Filter Topology

structure Fluid where
  bh : Tight.Case
  m : ℚ
  energy : ℚ
  radius : ℚ

namespace Fluid

def result (f : Fluid) (u : Domain) :=
  Raw.evaluate u.inputs f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T

noncomputable def residual (f : Fluid) (d c : ℝ) :=
  Mie.atDiameter (f.m:ℝ) f.bh.σ f.bh.e f.bh.p ((6:ℚ):ℝ) f.energy f.radius f.bh.T c d

noncomputable def pressure (f : Fluid) (c : ℚ) (d : ℝ) :=
  TH02.Formula.p (gasConstant : ℝ) (f.bh.T:ℝ) (c:ℝ) (deriv (f.residual d) (c:ℝ))

def R : ℚ := 8.31446261815324
theorem R_eq : (R:ℝ) = gasConstant := by norm_num [gasConstant,R]

def pressureBox (f : Fluid) (u : Domain) :=
  (I.pt (u.c * R * f.bh.T)).mul ((I.pt 1).add ((I.pt u.c).mul (f.result u).b.v))

def sensitivity (f : Fluid) (u : Domain) :=
  (I.pt (u.c * R * f.bh.T * u.c)).mul (f.result u).b.t

variable {f : Fluid} {u : Domain}

theorem validated (ok : (f.result u).ok) :
    ∃ g : ℝ → ℝ, ∀ d, u.d.Mem d →
      HasDerivAt (f.residual d) (g d) u.c ∧ (f.result u).b.Tracks g d := by
  let x := Check.evaluate u.inputs f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T
  have he : x.read = f.result u := evaluation_eq ..
  rw [← he] at ok ⊢
  obtain ⟨g,hg⟩ := x.sound ok (fun d => d) (fun _ => u.c)
  refine ⟨g,fun d hd => ?_⟩
  have h := hg d ⟨hd,1,by simpa [Domain.inputs] using I.mem_pt 1,hasDerivAt_id' _⟩
    (J.fixed (I.mem_pt u.c))
  exact ⟨h.1,h.2.2⟩

/-- Including the density-dependent ideal term gives the usual total
Helmholtz pressure. An additive temperature-only reference drops out. -/
theorem from_helmholtz (ok : (f.result u).ok) {d : ℝ} (hd : u.d.Mem d)
    (hc : 0 < (u.c:ℝ)) (b : ℝ) :
    f.pressure u.c d = (u.c:ℝ)^2 * gasConstant * f.bh.T *
      deriv (fun c => b + Real.log c + f.residual d c) (u.c:ℝ) := by
  obtain ⟨g,hg⟩ := validated ok
  have hr := (hg d hd).1
  have ht := ((Real.hasDerivAt_log hc.ne').const_add b).fun_add hr
  unfold pressure TH02.Formula.p TH02.Formula.z
  rw [ht.deriv,hr.deriv]
  field_simp

theorem pressure_ok (ok : (f.result u).ok) {d : ℝ} (hd : u.d.Mem d) :
    (f.pressureBox u).Mem (f.pressure u.c d) := by
  obtain ⟨g,hg⟩ := validated ok
  obtain ⟨h,h'⟩ := hg d hd
  have H := (I.mem_pt (u.c * R * f.bh.T)).mul
    ((I.mem_pt 1).add ((I.mem_pt u.c).mul h'.1))
  unfold pressure TH02.Formula.p TH02.Formula.z
  rw [h.deriv]
  simpa only [pressureBox,Rat.cast_mul,Rat.cast_one,R_eq] using H

/-- The derivative here is that of the complete pressure evaluated at
the actual density derivative of the pure Mie energy. -/
theorem pressure_hasDerivAt (ok : (f.result u).ok) {d : ℝ}
    (hd : d ∈ Ioo (u.d.lo:ℝ) (u.d.hi:ℝ)) :
    ∃ v, (f.sensitivity u).Mem v ∧ HasDerivAt (f.pressure u.c) v d := by
  obtain ⟨g,hg⟩ := validated ok
  obtain ⟨v,hv,dh⟩ := (hg d ⟨hd.1.le,hd.2.le⟩).2.2
  have he : ((u.c * R * f.bh.T * u.c : ℚ):ℝ) =
      (u.c:ℝ) * gasConstant * f.bh.T * u.c := by simp only [Rat.cast_mul,R_eq]
  have hmem := (I.mem_pt (u.c * R * f.bh.T * u.c)).mul hv
  rw [he, mul_assoc _ (u.c:ℝ) v] at hmem
  refine ⟨_,hmem,?_⟩
  apply HasDerivAt.congr_of_eventuallyEq
    (((dh.const_mul (u.c:ℝ)).const_add 1).const_mul ((u.c:ℝ)*gasConstant*f.bh.T))
  filter_upwards [Ioo_mem_nhds hd.1 hd.2] with x hx
  unfold pressure TH02.Formula.p TH02.Formula.z
  rw [(hg x ⟨hx.1.le,hx.2.le⟩).1.deriv]

theorem pressure_error (ok : (f.result u).ok) {x y L : ℝ}
    (hx : u.d.Mem x) (hy : u.d.Mem y)
    (hl : -L ≤ ((f.sensitivity u).lo:ℝ)) (hh : ((f.sensitivity u).hi:ℝ) ≤ L) :
    |f.pressure u.c x - f.pressure u.c y| ≤ L * |x-y| := by
  obtain ⟨g,hg⟩ := validated ok
  have aux (a b : ℝ) (ha : u.d.Mem a) (hb : u.d.Mem b) (hab : a < b) :
      |f.pressure u.c b - f.pressure u.c a| ≤ L * |b-a| := by
    have step : ∀ t ∈ Icc a b, (f.result u).b.Tracks g t := fun t ht =>
      (hg t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩).2
    have cont : ContinuousOn g (Icc a b) := by
      intro t ht
      obtain ⟨_,_,h⟩ := (step t ht).2
      exact h.continuousAt.continuousWithinAt
    have diff : ∀ t ∈ Ioo a b, HasDerivAt g (deriv g t) t := by
      intro t ht
      obtain ⟨v,_,h⟩ := (step t ⟨ht.1.le,ht.2.le⟩).2
      rwa [h.deriv]
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab cont diff
    obtain ⟨v,hv,h⟩ := (step t ⟨ht.1.le,ht.2.le⟩).2
    rw [h.deriv] at eq
    have hmem : (f.sensitivity u).Mem (((u.c * R * f.bh.T * u.c:ℚ):ℝ)*v) :=
      (I.mem_pt _).mul hv
    have hvb := abs_le.mpr (And.intro (hl.trans hmem.1) (hmem.2.trans hh))
    have id : f.pressure u.c b - f.pressure u.c a =
        (((u.c * R * f.bh.T * u.c:ℚ):ℝ)*v) * (b-a) := by
      unfold pressure TH02.Formula.p TH02.Formula.z
      rw [(hg b hb).1.deriv,(hg a ha).1.deriv, mul_assoc _ v (b-a),
        (eq_div_iff (sub_pos.mpr hab).ne').mp eq]
      simp only [Rat.cast_mul,R_eq]
      ring
    rw [id,abs_mul]
    exact mul_le_mul_of_nonneg_right hvb (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact aux x y hx hy h
  · simp [h]
  · exact aux y x hy hx h

def window (f : Fluid) (c : ℚ) : Domain :=
  ⟨c,⟨f.bh.d₂ - 2/1000000, f.bh.d₂ + 2/1000000⟩⟩

/-- A narrow open neighborhood also certifies the derivative at the
recorded diameter. A singleton would not justify a derivative. -/
def nearRecorded (f : Fluid) (c : ℚ) : Domain :=
  ⟨c,⟨f.bh.d₂ - 1/10^16, f.bh.d₂ + 1/10^16⟩⟩

def limit (f : Fluid) (c : ℚ) (L : ℚ) :=
  let u := f.window c
  let a := f.sensitivity u
  (f.result u).ok && (f.result (f.nearRecorded c)).ok && decide (0 ≤ L ∧ -L ≤ a.lo ∧ a.hi ≤ L)

def Certified (f : Fluid) (c L : ℚ) : Prop :=
  (f.pressureBox (f.nearRecorded c)).Mem (f.pressure c f.bh.d₂) ∧
  (∃ v, (f.sensitivity (f.nearRecorded c)).Mem v ∧ HasDerivAt (f.pressure c) v f.bh.d₂) ∧
  (∀ d : ℝ, |d - (f.bh.d₂ : ℝ)| < 2/1000000 →
    ∃ v, |v| ≤ (L:ℝ) ∧ HasDerivAt (f.pressure c) v d) ∧
  ∀ y : ℝ, y = f.bh.gl f.bh.r₂ ∨ y = f.bh.d₂ →
    |f.pressure c f.bh.exactD - f.pressure c y| ≤ (L:ℝ) / 1000000

theorem certify {c L : ℚ} (diam : Tight.Certified f.bh) (check : f.limit c L) :
    f.Certified c L := by
  let u := f.window c
  simp only [limit,Bool.and_eq_true_iff,decide_eq_true_eq] at check
  have hL : 0 ≤ (L:ℝ) := by exact_mod_cast check.2.1
  have hl : -(L:ℝ) ≤ ((f.sensitivity u).lo:ℝ) := by exact_mod_cast check.2.2.1
  have hh : ((f.sensitivity u).hi:ℝ) ≤ (L:ℝ) := by exact_mod_cast check.2.2.2
  have hd := diam _ (Or.inr (Or.inr (Or.inr rfl)))
  have ends : (u.d.lo:ℝ) = (f.bh.d₂:ℝ) - 2/1000000 ∧
      (u.d.hi:ℝ) = (f.bh.d₂:ℝ) + 2/1000000 := by
    norm_num [u,window]
  have hi : (f.bh.d₂:ℝ) ∈ Ioo ((f.nearRecorded c).d.lo:ℝ) ((f.nearRecorded c).d.hi:ℝ) := by
    norm_num [nearRecorded]
  refine ⟨pressure_ok check.1.2 ⟨hi.1.le,hi.2.le⟩,
    pressure_hasDerivAt check.1.2 hi,?_,?_⟩
  · intro d h
    have hi : d ∈ Ioo (u.d.lo:ℝ) (u.d.hi:ℝ) := by
      rw [ends.1,ends.2,mem_Ioo]
      rw [abs_lt] at h
      constructor <;> linarith
    obtain ⟨v,hv,dh⟩ := pressure_hasDerivAt (u := u) check.1.1 hi
    exact ⟨v,abs_le.mpr ⟨hl.trans hv.1,hv.2.trans hh⟩,dh⟩
  · intro y hy
    have h := diam y (hy.elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inr a))))
    have H := h
    rw [abs_le] at hd H
    have hs : u.d.Mem f.bh.exactD ∧ u.d.Mem y := by
      simp only [I.Mem,ends.1,ends.2]
      constructor <;> constructor <;> linarith
    refine (pressure_error (u := u) check.1.1 hs.1 hs.2 hl hh).trans ?_
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hL

end Fluid
end MieCheck
