import PCFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pure PC-SAFT domain. c is mol/m³ and scale converts c to particles/Å³.
The conservative cap uses σ in place of d(T). No stability follows from η < 1. -/
noncomputable section
namespace LeanSAFT.PC
open Real
def scale : ℝ := 602214076 / 1000000000000000
theorem scale_pos : 0 < scale := by norm_num [scale]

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

end LeanSAFT.PC
