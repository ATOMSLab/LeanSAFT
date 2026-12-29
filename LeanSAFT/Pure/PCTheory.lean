module

public import LeanSAFT.Pure.PCSAFT
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Pure PC-SAFT domain. c is mol/m³ and scale converts c to particles/Å³.
The conservative cap uses σ in place of d(T). No stability follows from η < 1. -/
@[expose] public section

noncomputable section
namespace LeanSAFT.Pure.PC
open Real
abbrev scale : ℝ := numberScale
theorem scale_pos : 0 < scale := by norm_num [scale, numberScale]

variable {m s e T c y : ℝ}

theorem diameter_bounds (hs : 0 < s) (he : 0 < e) (ht : 0 < T) :
    22/25*s < diameter Real.exp s e T ∧ diameter Real.exp s e T < s := by
  have hu : Real.exp (-(3*e/T)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hl := Real.exp_pos (-(3*e/T))
  unfold diameter
  constructor
  · rw [mul_comm (22/25)]
    exact mul_lt_mul_of_pos_left (by linarith) hs
  · exact (mul_lt_mul_of_pos_left (show 1 - 3/25*Real.exp (-(3*e/T)) < 1 by linarith) hs).trans_eq
      (mul_one _)

def eta (m s e T c : ℝ) := packing π m (c*scale) (diameter Real.exp s e T)
def upper (m s c : ℝ) := packing π m (c*scale) s

theorem packing_bounds (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e)
    (ht : 0 < T) (hc : 0 ≤ c) :
    0 ≤ eta m s e T c ∧ eta m s e T c ≤ upper m s c := by
  obtain ⟨hl,hu⟩ := diameter_bounds hs he ht
  have hd : 0 < diameter Real.exp s e T := lt_trans (by positivity) hl
  have hscale := scale_pos
  have hm' : 0 < m := by linarith
  unfold eta upper packing
  constructor
  · positivity
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hu.le 3) (by positivity)

theorem packing_strict (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e)
    (ht : 0 < T) (hc : 0 < c) :
    (22/25:ℝ)^3 * upper m s c < eta m s e T c ∧ eta m s e T c < upper m s c := by
  obtain ⟨hl,hu⟩ := diameter_bounds hs he ht
  have hd : 0 < diameter Real.exp s e T := lt_trans (by positivity) hl
  have hscale := scale_pos
  have hm' : 0 < m := by linarith
  have hpos : 0 < π/6*(c*scale)*m := by positivity
  unfold eta upper packing
  constructor
  · have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl (by positivity) (by decide : 3 ≠ 0)) hpos
    rw [mul_pow] at h
    linarith
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu hd.le (by decide : 3 ≠ 0)) hpos

theorem packing_domain (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e)
    (ht : 0 < T) (hc : 0 ≤ c) (cap : upper m s c < 1) :
    0 ≤ eta m s e T c ∧ eta m s e T c < 1 := by
  obtain ⟨lo,hi⟩ := packing_bounds hm hs he ht hc
  exact ⟨lo, hi.trans_lt cap⟩

theorem contact_pos (hy : y < 1) : 0 < contact y := by
  have hg : 0 < 1-y := by linarith
  exact div_pos (by linarith) (pow_pos hg 3)

/-- Clearing the denominators leaves a polynomial with nonnegative terms in
y and u = 1-y. This deals with the negative coefficient of corrB for m > 1. -/
theorem correction_order (h0 : 0 ≤ y) (hy : y < 1) : corrB y ≤ corrA y := by
  have hu : 0 < 1-y := by linarith
  have hv : 0 < 2-y := by linarith
  have h : corrA y - corrB y =
      y * (6 + 6*(1-y) + y*(2*(1-y)^4 + 8*(1-y)^3 + 15*(1-y)^2 + 8*(1-y))) /
      ((1-y)^4 * (2-y)^2) := by
    unfold corrA corrB
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem denom_bound (hm : 1 ≤ m) (h0 : 0 ≤ y) (hy : y < 1) : 1 ≤ denom m y := by
  have ha : 0 ≤ corrA y := by
    have h : 0 < 8-2*y := by linarith
    unfold corrA
    positivity
  have h := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (correction_order h0 hy))
  unfold denom
  linarith

theorem correction_bounds (hm : 1 ≤ m) (h0 : 0 ≤ y) (hy : y < 1) :
    0 < correction m y ∧ correction m y ≤ 1 := by
  have h := denom_bound hm h0 hy
  have hp : 0 < denom m y := by linarith
  exact ⟨one_div_pos.mpr hp, (div_le_iff₀ hp).mpr (by simpa using h)⟩


open TH03 (Plane)
open TH02.Reduced (point total lift)
variable {x : Plane} {m s e : ℝ} {y : Plane → ℝ}

def packingField (m s e : ℝ) (z : Plane) := eta m s e z.1 z.2
def energy (m s e : ℝ) (z : Plane) :=
  residual Real.exp Real.log Real.pi scale m s e z.1 z.2

theorem diameter_regular (s e : ℝ) (ht : 0 < x.1) :
    ContDiffAt ℝ 2 (fun z : Plane => diameter Real.exp s e z.1) x := by
  have h : ContDiffAt ℝ 2 (fun z : Plane => 3*e/z.1) x :=
    contDiffAt_const.fun_div contDiffAt_fst ht.ne'
  exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul h.neg.exp))

theorem packing_regular (m s e : ℝ) (ht : 0 < x.1) :
    ContDiffAt ℝ 2 (packingField m s e) x :=
  ((contDiffAt_const.mul (contDiffAt_snd.mul contDiffAt_const)).mul contDiffAt_const).mul
    ((diameter_regular s e ht).pow 3)

theorem contact_regular (h : ContDiffAt ℝ 2 y x) (h1 : y x < 1) :
    ContDiffAt ℝ 2 (fun z => contact (y z)) x := by
  unfold contact
  have hg := sub_pos.mpr h1
  fun_prop (disch := positivity)

theorem hard_regular (m : ℝ) (h : ContDiffAt ℝ 2 y x) (h1 : y x < 1) :
    ContDiffAt ℝ 2 (fun z => hard Real.log m (y z)) x := by
  have hs : ContDiffAt ℝ 2 (fun z => spheres m (y z)) x := by
    have hg := sub_pos.mpr h1
    unfold spheres
    fun_prop (disch := positivity)
  exact hs.add (contDiffAt_const.mul ((contact_regular h h1).log (contact_pos h1).ne'))

theorem correction_regular (hm : 1 ≤ m) (h : ContDiffAt ℝ 2 y x)
    (h0 : 0 ≤ y x) (h1 : y x < 1) :
    ContDiffAt ℝ 2 (fun z => correction m (y z)) x := by
  have hg : 0 < 1 - y x := sub_pos.mpr h1
  have hj : 0 < 2 - y x := by linarith
  have ha : ContDiffAt ℝ 2 (fun z => corrA (y z)) x := by
    unfold corrA
    fun_prop (disch := positivity)
  have hb : ContDiffAt ℝ 2 (fun z => corrB (y z)) x := by
    unfold corrB
    fun_prop (disch := positivity)
  have hd : ContDiffAt ℝ 2 (fun z => denom m (y z)) x :=
    (contDiffAt_const.add (contDiffAt_const.mul ha)).add (contDiffAt_const.mul hb)
  have hp : 0 < denom m (y x) := lt_of_lt_of_le zero_lt_one (denom_bound hm h0 h1)
  exact contDiffAt_const.fun_div hd hp.ne'

theorem poly_regular (a : List ℝ) (h : ContDiffAt ℝ 2 y x) :
    ContDiffAt ℝ 2 (fun z => poly (y z) a) x := by
  induction a with
  | nil => exact contDiffAt_const
  | cons b rest ih =>
    simp only [poly]
    exact contDiffAt_const.add (h.mul ih)

theorem dispersion_regular (s e : ℝ) (a b : List ℝ) (hm : 1 ≤ m) (ht : 0 < x.1)
    (h : ContDiffAt ℝ 2 y x) (h0 : 0 ≤ y x) (h1 : y x < 1) :
    ContDiffAt ℝ 2 (fun z : Plane => dispersion π m s e z.1 (z.2*scale) (y z) a b) x := by
  have he : ContDiffAt ℝ 2 (fun z : Plane => e/z.1) x :=
    contDiffAt_const.fun_div contDiffAt_fst ht.ne'
  have hl : ContDiffAt ℝ 2 (fun z : Plane => π*(z.2*scale)*m*m*s^3*(e/z.1)) x := by
    fun_prop (disch := positivity)
  have hc := correction_regular hm h h0 h1
  refine (hl.mul ?_).neg
  exact (contDiffAt_const.mul (poly_regular a h)).add
    (((contDiffAt_const.mul hc).mul he).mul (poly_regular b h))

theorem residual_regular (hm : 1 ≤ m) (ht : 0 < x.1)
    (h0 : 0 ≤ packingField m s e x) (h1 : packingField m s e x < 1) :
    ContDiffAt ℝ 2 (energy m s e) x := by
  have h := packing_regular m s e ht
  exact (hard_regular m h h1).add
    (dispersion_regular s e (coeffI m) (coeffJ m) hm ht h h0 h1)

theorem from_cap (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e) (ht : 0 < x.1)
    (hc : 0 ≤ x.2) (hu : upper m s x.2 < 1) : ContDiffAt ℝ 2 (energy m s e) x := by
  obtain ⟨h0,h1⟩ := packing_domain hm hs he ht hc hu
  exact residual_regular hm ht h0 h1

theorem zero_residual (m s e T : ℝ) : energy m s e (T,0) = 0 := by
  simp [energy, residual, hard, spheres, chain, contact, packing, dispersion]

theorem pressure_pc {b : ℝ → ℝ} {n R : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e)
    (ht : 0 < x.1) (hn : 0 < n) (hv : 0 < x.2) (hu : upper m s (n/x.2) < 1)
    (hb : ContDiffAt ℝ 2 b x.1) :
    TH02.slicePressure (lift n R (total b (energy m s e))) x =
      TH02.Formula.p R x.1 (n/x.2) (TH02.Reduced.dC (energy m s e) (point n x)) :=
  TH02.Reduced.pressure_eq hb
    (from_cap (x := point n x) hm hs he ht (div_pos hn hv).le hu) hn.ne' hv.ne'


/-- Two cross-associating sites, one of each type. κ is dimensionless. -/
def coupling (m s e eb k : ℝ) (z : Plane) : ℝ :=
  z.2 * scale * (k*s^3) * (Real.exp (eb/z.1)-1) * contact (packingField m s e z)

def associatingEnergy (m s e eb k : ℝ) (z : Plane) :=
  energy m s e z + association (coupling m s e eb k z)

theorem associating {m s e eb k : ℝ} {z : Plane}
    (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e) (hb : 0 ≤ eb) (hk : 0 ≤ k)
    (ht : 0 < z.1) (hc : 0 ≤ z.2) (hu : upper m s z.2 < 1) :
    (∃! pair, PhysicalSites (coupling m s e eb k z) pair) ∧
    ContDiffAt ℝ 2 (associatingEnergy m s e eb k) z := by
  obtain ⟨h0,h1⟩ := packing_domain hm hs he ht hc hu
  have hg := contact_pos h1
  have hscale := scale_pos
  have hex : 0 ≤ Real.exp (eb/z.1)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg hb ht.le))
  have hn : 0 ≤ coupling m s e eb k z := by
    unfold coupling packingField
    positivity
  have ht' : ContDiffAt ℝ 2 (fun x : Plane => eb/x.1) z :=
    contDiffAt_const.fun_div contDiffAt_fst ht.ne'
  have hg' := contact_regular (packing_regular m s e ht) h1
  have hd : ContDiffAt ℝ 2 (coupling m s e eb k) z :=
    (((contDiffAt_snd.mul contDiffAt_const).mul contDiffAt_const).mul
      (ht'.exp.sub contDiffAt_const)).mul hg'
  exact ⟨existsUnique_physical_sites hn,
    (residual_regular hm ht h0 h1).add (assoc_regular hd hn)⟩

theorem ethanol_domain {T c : ℝ} (ht : 0 < T) (hc : 0 ≤ c) (hu : c ≤ 17000) :
    (∃! pair, PhysicalSites
      (coupling 2.3827 3.1771 198.24 2653.4 0.032384 (T,c)) pair) ∧
    ContDiffAt ℝ 2 (associatingEnergy 2.3827 3.1771 198.24 2653.4 0.032384) (T,c) := by
  apply associating (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hc
  have hpi := Real.pi_lt_d2.le
  have hscale := scale_pos
  change upper _ _ c < 1
  unfold upper packing
  apply lt_of_le_of_lt (b := (3.15:ℝ)/6*(17000*scale)*2.3827*3.1771^3)
  · gcongr
  · norm_num [scale, numberScale]


/-- The executable 2B formula, interpreted at ℝ, meets the smoothness
hypothesis in TH-02 throughout the conservative packing domain. -/
theorem alpha_regular {T c eb k : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e)
    (hb : 0 ≤ eb) (hk : 0 ≤ k) (ht : 0 < T) (hc : 0 ≤ c) (hu : upper m s c < 1) :
    ContDiffAt ℝ 2 (fun z : Plane => alpha m s e eb k z.1 z.2) (T, c) :=
  (associating (z := (T, c)) hm hs he hb hk ht hc hu).2

theorem pressure_2B {b : ℝ → ℝ} {n R eb k : ℝ}
    (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < e) (heb : 0 ≤ eb) (hk : 0 ≤ k)
    (ht : 0 < x.1) (hn : 0 < n) (hv : 0 < x.2) (hu : upper m s (n/x.2) < 1)
    (hb : ContDiffAt ℝ 2 b x.1) :
    let r := fun z : Plane => alpha m s e eb k z.1 z.2
    TH02.slicePressure (lift n R (total b r)) x =
      TH02.Formula.p R x.1 (n/x.2) (TH02.Reduced.dC r (point n x)) :=
  TH02.Reduced.pressure_eq hb
    (alpha_regular hm hs he heb hk ht (div_pos hn hv).le hu) hn.ne' hv.ne'

end LeanSAFT.Pure.PC
