module

public import LeanSAFT.Spinodal
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.SoftSAFT

@[expose] noncomputable def expTaylor13 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 14, x ^ k / k.factorial

private theorem iteratedDeriv_exp_eq (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

/-- The order-13 exponential Taylor polynomial is a lower bound by the even remainder power. -/
theorem expTaylor13_le_exp (x : ℝ) : expTaylor13 x ≤ Real.exp x := by
  by_cases hx : x = 0
  · subst x
    norm_num [expTaylor13, Finset.sum_range_succ, Nat.factorial]
  have hDiff := uniqueDiffOn_uIcc (Ne.symm hx)
  obtain ⟨c, _, hRem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 13) (Ne.symm hx) Real.contDiff_exp.contDiffOn
  have hTaylor : taylorWithinEval Real.exp 13 (Set.uIcc 0 x) 0 x = expTaylor13 x := by
    rw [taylor_within_apply, expTaylor13]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hDiff Real.contDiff_exp.contDiffAt
      Set.left_mem_uIcc, iteratedDeriv_exp_eq]
    simp [div_eq_mul_inv, mul_comm]
  rw [hTaylor, iteratedDeriv_exp_eq, sub_zero] at hRem
  apply sub_nonneg.mp
  rw [hRem]
  have hPow : 0 ≤ x ^ 14 := by positivity
  exact div_nonneg (mul_nonneg (Real.exp_pos c).le hPow) (by positivity)

/-- Polynomial upper envelope for the cleared residual when the damped series is nonpositive. -/
@[expose] noncomputable def upperPressureResidual (t m target r : ℝ) : ℝ :=
  let s := m * r
  let a := JZG.densitySeries s 1 (JZG.polynomialCoefficients Real.sqrt t) 2
  let b := JZG.densitySeries s 2 (JZG.dampedCoefficients t) 3
  (r * t + (a + expTaylor13 (-(3 * s ^ 2)) * b) - target) * Chain.contact t s +
    r * t * (1 - m) * s * Chain.contactSlope t s

theorem pressure_lt_of_upperResidual_neg {t m target r : ℝ}
    (hg : 0 < Chain.contact t (m * r))
    (hDamped : JZG.densitySeries (m * r) 2 (JZG.dampedCoefficients t) 3 ≤ 0)
    (hUpper : upperPressureResidual t m target r < 0) :
    pressure t m r < target := by
  have hExp := mul_le_mul_of_nonpos_right (expTaylor13_le_exp (-(3 * (m * r) ^ 2))) hDamped
  have hEnv : bracketResidual t m target r ≤ upperPressureResidual t m target r := by
    unfold bracketResidual upperPressureResidual
    dsimp only
    rw [BracketChecker.residualPressure_eq_series]
    unfold JZG.residualPressureFromCoefficients JZG.damping
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (add_le_add_right (add_le_add_right hExp _) _) _) hg.le) _
  have hSign := hEnv.trans_lt hUpper
  rw [bracketResidual_eq _ _ _ _ hg] at hSign
  exact sub_neg.mp (lt_of_mul_lt_mul_right (by simpa only [zero_mul] using hSign) hg.le)

theorem on_Icc_join {lo mid hi : ℝ} {p : ℝ → Prop}
    (hLeft : ∀ x ∈ Set.Icc lo mid, p x) (hRight : ∀ x ∈ Set.Icc mid hi, p x) :
    ∀ x ∈ Set.Icc lo hi, p x := by
  intro x hx
  rcases le_total x mid with h | h
  · exact hLeft x ⟨hx.1, h⟩
  · exact hRight x ⟨h, hx.2⟩

/-- Bound the cleared slope using its value at a center and a bound on its rate of change. -/
theorem segmentSlope_pos_of_center {t m lo hi center radius rate : ℝ}
    (hc : center ∈ Set.Icc lo hi) (hRateNonneg : 0 ≤ rate)
    (hRadius : center - lo ≤ radius ∧ hi - center ≤ radius)
    (hRate : ∀ s ∈ Set.Icc lo hi, |segmentSlopeRate t m s (JZG.damping Real.exp s)| ≤ rate)
    (hCenter : rate * radius < segmentSlope t m center) :
    ∀ s ∈ Set.Icc lo hi, 0 < segmentSlope t m s := by
  intro s hs
  have hDistance : |s - center| ≤ radius := abs_le.mpr
    ⟨by linarith only [hRadius.1, hs.1], by linarith only [hRadius.2, hs.2]⟩
  have hBound := (convex_Icc (𝕜 := ℝ) lo hi).norm_image_sub_le_of_norm_deriv_le
    (f := segmentSlope t m) (fun z _ => (segmentSlope_hasDerivAt t m z).differentiableAt)
    (fun z hz => by rw [Real.norm_eq_abs, (segmentSlope_hasDerivAt t m z).deriv]; exact hRate z hz)
    hc hs
  simp only [Real.norm_eq_abs] at hBound
  have hChange := (neg_abs_le (segmentSlope t m s - segmentSlope t m center)).trans'
    (neg_le_neg (hBound.trans (mul_le_mul_of_nonneg_left hDistance hRateNonneg)))
  linarith only [hChange, hCenter]

namespace BracketChecker

/-- Transfer a rate bound checked with an independent damping variable. -/
theorem segmentSlopeRate_abs_le_of_damping {t m s lo hi bound : ℝ}
    (hDamping : Real.exp (-(3 * s ^ 2)) ∈ Set.Icc lo hi)
    (hBound : ∀ damp ∈ Set.Icc lo hi, |segmentSlopeRate t m s damp| ≤ bound) :
    |segmentSlopeRate t m s (JZG.damping Real.exp s)| ≤ bound :=
  hBound _ hDamping

end BracketChecker
end LeanSAFT.SoftSAFT
