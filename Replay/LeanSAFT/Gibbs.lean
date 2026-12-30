module

public import LeanSAFT.BracketChecker
import all LeanSAFT.SoftSAFT
import all LeanSAFT.LennardJones
import all LeanSAFT.Chain
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Filter Topology

namespace LeanSAFT.SoftSAFT

/-- The fixed-temperature, fixed-pressure Gibbs potential per molecule, divided by k_B T,
    up to the common density-independent ideal reference term. At a pressure root this
    is the reduced Gibbs energy of that homogeneous state. -/
@[expose] noncomputable def gibbsAtPressure (t m target r : ℝ) : ℝ :=
  Real.log r + alpha t m r + target / (t * r)

private theorem alpha_differentiableAt (t m r : ℝ) (hg : 0 < Chain.contact t (m * r)) :
    DifferentiableAt ℝ (alpha t m) r := by
  have hRef := (JZG.alphaResidual_differentiableAt t (m * r)).hasDerivAt
  have hScaled := (hRef.comp r (hasDerivAt_const_mul m)).const_mul m
  exact (hScaled.fun_add (Chain.alpha_hasDerivAt t m r hg)).differentiableAt

theorem gibbsAtPressure_hasDerivAt (t m target r : ℝ) (ht : t ≠ 0) (hr : r ≠ 0)
    (hg : 0 < Chain.contact t (m * r)) :
    HasDerivAt (gibbsAtPressure t m target) ((pressure t m r - target) / (t * r ^ 2)) r := by
  have hAlpha := (alpha_differentiableAt t m r hg).hasDerivAt
  have hPV := (hasDerivAt_const r target).fun_div ((hasDerivAt_id r).const_mul t)
    (mul_ne_zero ht hr)
  convert ((Real.hasDerivAt_log hr).fun_add hAlpha).fun_add hPV using 1
  · rfl
  · rw [pressure_fromHelmholtz t m r ht hg]
    unfold pressureFromResidualSlope
    simp only [id_eq, zero_mul, mul_one]
    field_simp
    ring

/-- At a pressure root, the sign of Gibbs curvature is the sign of the isothermal pressure slope. -/
theorem gibbsAtPressure_curvature_at_root (t m target r : ℝ) (ht : t ≠ 0) (hr : 0 < r)
    (hg : 0 < Chain.contact t (m * r)) (hRoot : pressure t m r = target) :
    deriv (deriv (gibbsAtPressure t m target)) r = deriv (pressure t m) r / (t * r ^ 2) := by
  have hContinuous : ContinuousAt (fun x : ℝ => Chain.contact t (m * x)) r :=
    ((Chain.contact_hasDerivAt t (m * r)).comp r (hasDerivAt_const_mul m)).continuousAt
  have hgNear : ∀ᶠ x in 𝓝 r, 0 < Chain.contact t (m * x) :=
    hContinuous.eventually (eventually_gt_nhds hg)
  have hEq : deriv (gibbsAtPressure t m target) =ᶠ[𝓝 r]
      fun x => (pressure t m x - target) / (t * x ^ 2) := by
    filter_upwards [eventually_gt_nhds hr, hgNear] with x hx hgx
    exact (gibbsAtPressure_hasDerivAt t m target x ht hx.ne' hgx).deriv
  have hPressure := pressure_hasDerivAt t m r hg
  have hDen := (hasDerivAt_pow 2 r).const_mul t
  have hQuot := (hPressure.sub_const target).fun_div hDen (mul_ne_zero ht (pow_ne_zero _ hr.ne'))
  rw [hEq.deriv_eq, hQuot.deriv, hPressure.deriv, hRoot]
  simp only [sub_self, zero_mul, sub_zero]
  field_simp

theorem gibbsAtPressure_stationary_at_root (t m target r : ℝ) (ht : t ≠ 0) (hr : r ≠ 0)
    (hg : 0 < Chain.contact t (m * r)) (hRoot : pressure t m r = target) :
    deriv (gibbsAtPressure t m target) r = 0 := by
  rw [(gibbsAtPressure_hasDerivAt t m target r ht hr hg).deriv, hRoot, sub_self, zero_div]

theorem gibbsAtPressure_localMin_of_slope {t m target r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hg : 0 < Chain.contact t (m * r)) (hRoot : pressure t m r = target)
    (hSlope : 0 < deriv (pressure t m) r) : IsLocalMin (gibbsAtPressure t m target) r := by
  apply isLocalMin_of_deriv_deriv_pos
  · rw [gibbsAtPressure_curvature_at_root t m target r ht.ne' hr hg hRoot]
    exact div_pos hSlope (mul_pos ht (pow_pos hr _))
  · exact gibbsAtPressure_stationary_at_root t m target r ht.ne' hr.ne' hg hRoot
  · exact (gibbsAtPressure_hasDerivAt t m target r ht.ne' hr.ne' hg).continuousAt

theorem gibbsAtPressure_localMax_of_slope {t m target r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hg : 0 < Chain.contact t (m * r)) (hRoot : pressure t m r = target)
    (hSlope : deriv (pressure t m) r < 0) : IsLocalMax (gibbsAtPressure t m target) r := by
  apply isLocalMax_of_deriv_deriv_neg
  · rw [gibbsAtPressure_curvature_at_root t m target r ht.ne' hr hg hRoot]
    exact div_neg_of_neg_of_pos hSlope (mul_pos ht (pow_pos hr _))
  · exact gibbsAtPressure_stationary_at_root t m target r ht.ne' hr.ne' hg hRoot
  · exact (gibbsAtPressure_hasDerivAt t m target r ht.ne' hr.ne' hg).continuousAt

/-- The residual Helmholtz expression with its two transcendental inputs separated for enclosures. -/
@[expose] noncomputable def alphaWithDampingAndLog (t m r damp contactLog : ℝ) : ℝ :=
  let s := m * r
  m * t⁻¹ * (JZG.polynomialEnergy Nat.cast s (JZG.polynomialCoefficients Real.sqrt t) 1 +
    JZG.dampedEnergy Nat.cast s damp (JZG.dampedCoefficients t) 0) + (1 - m) * contactLog

theorem alpha_eq_with_damping_and_log (t m r : ℝ) :
    alpha t m r = alphaWithDampingAndLog t m r (JZG.damping Real.exp (m * r))
      (Real.log (Chain.contact t (m * r))) := by
  unfold alpha alphaWithDampingAndLog alphaFromParts JZG.alphaResidual Chain.alpha Chain.alphaFromContact
  simp only [div_eq_mul_inv]
  ring

theorem alpha_mem_of_enclosures {t m r dlo dhi llo lhi alo ahi : ℝ}
    (hDamp : Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc dlo dhi)
    (hLog : Real.log (Chain.contact t (m * r)) ∈ Set.Icc llo lhi)
    (hBounds : ∀ damp ∈ Set.Icc dlo dhi, ∀ contactLog ∈ Set.Icc llo lhi,
      alphaWithDampingAndLog t m r damp contactLog ∈ Set.Icc alo ahi) :
    alpha t m r ∈ Set.Icc alo ahi := by
  rw [alpha_eq_with_damping_and_log]
  exact hBounds _ hDamp _ hLog

namespace BracketChecker

theorem bracketSlope_neg_of_damping {t m r lo hi : ℝ}
    (hDamping : Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc lo hi)
    (hSlope : ∀ damp ∈ Set.Icc lo hi, bracketSlopeWithDamping t m r damp < 0) :
    bracketSlope t m r < 0 := hSlope _ hDamping

theorem log_mem_of_taylor {x xlo xhi lo hi : ℝ} (hx : x ∈ Set.Icc xlo xhi)
    (hPos : 0 < xlo)
    (hLo : |lo / 4| ≤ 1) (hLoNonneg : 0 ≤ taylor lo - remainder lo)
    (hHi : |hi / 4| ≤ 1) (hHiNonneg : 0 ≤ taylor hi - remainder hi)
    (hLower : (taylor lo + remainder lo) ^ 4 ≤ xlo)
    (hUpper : xhi ≤ (taylor hi - remainder hi) ^ 4) :
    Real.log x ∈ Set.Icc lo hi := by
  have hxPos := hPos.trans_le hx.1
  exact ⟨(Real.le_log_iff_exp_le hxPos).mpr
    ((exp_taylor_mem hLo hLoNonneg).2.trans (hLower.trans hx.1)),
    (Real.log_le_iff_le_exp hxPos).mpr
      (hx.2.trans (hUpper.trans (exp_taylor_mem hHi hHiNonneg).1))⟩

/-- Certify a log enclosure from the argument's rational interval. -/
macro "check_log_interval" " from " h:term : tactic =>
  `(tactic| (apply log_mem_of_taylor $h <;>
    norm_num [taylor, remainder, Finset.sum_range_succ, Nat.factorial]))

/-- Certify residual Helmholtz bounds with an exact square root and damping and log intervals. -/
macro "check_alpha_interval" " using " hs:term ", " hd:term ", " hl:term : tactic => do
  let precision := Lean.mkIdent `prec
  `(tactic| (
    refine alpha_mem_of_enclosures $hd $hl ?_
    intro damp hDamp contactLog hContactLog
    have hSqrt := $hs
    norm_num at hSqrt
    norm_num [alphaWithDampingAndLog, JZG.polynomialCoefficients, JZG.dampedCoefficients,
      JZG.polynomialEnergy, JZG.dampedEnergy, JZG.gaussianMoment]
    all_goals rw [hSqrt]
    all_goals try simp only [div_eq_mul_inv]
    all_goals norm_num
    all_goals dyadic_interval +kernel [$precision:ident := 64]))

end BracketChecker
end LeanSAFT.SoftSAFT
