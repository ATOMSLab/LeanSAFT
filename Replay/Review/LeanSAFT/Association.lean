module

public import LeanSAFT.AssociationEvaluation
public import LeanSAFT.PolynomialCertificate
public import LeanSAFT.BracketChecker
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.Association

private theorem radical_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < Real.sqrt (1 + 4 * k) :=
  Real.sqrt_pos.2 (by linarith)

theorem siteFraction_spec {k : ℝ} (hk : 0 ≤ k) :
    0 < siteFraction Real.sqrt k ∧ siteFraction Real.sqrt k ≤ 1 ∧
      siteFraction Real.sqrt k + k * siteFraction Real.sqrt k ^ 2 = 1 := by
  have hRad := radical_pos hk
  have hSq := Real.sq_sqrt (show 0 ≤ 1 + 4 * k by linarith)
  have hOne : 1 ≤ Real.sqrt (1 + 4 * k) := by
    by_contra! hlt
    have hProd := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg zero_lt_one hRad.le)
    nlinarith only [hProd, hSq, hk]
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  unfold siteFraction
  refine ⟨div_pos (by norm_num) hDen, (div_le_iff₀ hDen).mpr (by linarith), ?_⟩
  field_simp [hDen.ne']
  nlinarith only [hSq]

/-- On the positive branch, the scalar mass-action equation determines the site fraction. -/
theorem eq_siteFraction {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x)
    (hMass : x + k * x ^ 2 = 1) : x = siteFraction Real.sqrt k := by
  have hRef := siteFraction_spec hk
  have hFactor : 0 < 1 + k * (x + siteFraction Real.sqrt k) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk (add_nonneg hx.le hRef.1.le))
  have hProduct : (x - siteFraction Real.sqrt k) * (1 + k * (x + siteFraction Real.sqrt k)) = 0 := by
    linear_combination hMass - hRef.2.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right hFactor.ne')

/-- The admissible fractions and the two symmetric cross-bonding balances. -/
def PhysicalSites (k : ℝ) (x : ℝ × ℝ) : Prop :=
  (0 < x.1 ∧ x.1 ≤ 1) ∧ (0 < x.2 ∧ x.2 ≤ 1) ∧
    x.1 + k * x.1 * x.2 = 1 ∧ x.2 + k * x.1 * x.2 = 1

/-- A pure symmetric two-site balance has one physical pair, with equal fractions. -/
theorem existsUnique_physical_sites {k : ℝ} (hk : 0 ≤ k) :
    ∃! x, PhysicalSites k x := by
  have h := siteFraction_spec hk
  have hMass : siteFraction Real.sqrt k + k * siteFraction Real.sqrt k *
      siteFraction Real.sqrt k = 1 := by
    linear_combination h.2.2
  refine ⟨(siteFraction Real.sqrt k, siteFraction Real.sqrt k),
    ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.1⟩, hMass, hMass⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, _, hA, hB⟩
  have hab : a = b := by linarith only [hA, hB]
  have haMass : a + k * a ^ 2 = 1 := by
    rw [← hab] at hA
    simpa only [pow_two, mul_assoc] using hA
  have haEq := eq_siteFraction hk ha.1 haMass
  exact Prod.ext haEq (hab.symm.trans haEq)

theorem siteFraction_zero : siteFraction Real.sqrt (0 : ℝ) = 1 := by
  norm_num [siteFraction]

theorem siteFraction_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt (siteFraction Real.sqrt)
      (-(siteFraction Real.sqrt k ^ 2) / Real.sqrt (1 + 4 * k)) k := by
  have hRad := radical_pos hk
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  have hArg : HasDerivAt (fun z : ℝ => 1 + 4 * z) 4 k := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id k).const_mul (4 : ℝ)).const_add 1
  have hRoot := (Real.hasDerivAt_sqrt (show 1 + 4 * k ≠ 0 by linarith)).comp k hArg
  convert (hasDerivAt_const k (2 : ℝ)).fun_div (hRoot.const_add 1) hDen.ne' using 1
  · rfl
  · simp only [Function.comp_apply, zero_mul, zero_sub, siteFraction]
    field_simp [hRad.ne', hDen.ne']
    ring

/-- The derivative of the two-site Helmholtz term with respect to coupling is -X². -/
theorem alphaFromCoupling_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt (fun q => alphaFromSiteFraction Real.log (siteFraction Real.sqrt q))
      (-(siteFraction Real.sqrt k ^ 2)) k := by
  have hX := siteFraction_hasDerivAt hk
  have hLog := (Real.hasDerivAt_log (siteFraction_spec hk).1.ne').comp k hX
  have hRad := radical_pos hk
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  convert ((hLog.const_mul 2).fun_sub hX).add_const 1 using 1
  · rfl
  · unfold siteFraction
    field_simp [hRad.ne', hDen.ne']
    ring

@[expose] noncomputable def bondingIntegral (t s : ℝ) : ℝ :=
  integralFromCoefficients (bondingCoefficients t) s

noncomputable def bondingIntegralSlope (t s : ℝ) : ℝ :=
  integralSlopeFromCoefficients Nat.cast (bondingCoefficients t) s

theorem bondingIntegral_hasDerivAt (t s : ℝ) :
    HasDerivAt (bondingIntegral t) (bondingIntegralSlope t s) s := by
  have h := (SoftSAFT.densitySeries_hasDerivAt s 1 (bondingCoefficients t) 0).div_const (38400 : ℝ)
  convert h using 1
  · rfl
  · simp [bondingIntegralSlope, integralSlopeFromCoefficients, bondingCoefficients, JZG.densitySeries,
      SoftSAFT.seriesSlope, Chain.contactDerivative, Chain.differentiatedCoefficients]

/-- The reduced coupling at fixed temperature, segment count and bonding scale. -/
noncomputable def coupling (t m scale r : ℝ) : ℝ :=
  couplingFromIntegral scale r (bondingIntegral t (m * r))

noncomputable def couplingSlope (t m scale r : ℝ) : ℝ :=
  couplingSlopeFromIntegral scale m r (bondingIntegral t (m * r)) (bondingIntegralSlope t (m * r))

theorem coupling_hasDerivAt (t m scale r : ℝ) :
    HasDerivAt (coupling t m scale) (couplingSlope t m scale r) r := by
  have hI := (bondingIntegral_hasDerivAt t (m * r)).comp r (hasDerivAt_const_mul m)
  convert ((hasDerivAt_id r).fun_mul hI).const_mul scale using 1
  · funext y
    simp only [coupling, couplingFromIntegral, id_eq, Function.comp_apply]
    ring
  · simp only [couplingSlope, couplingSlopeFromIntegral, id_eq, Function.comp_apply, one_mul]
    ring

noncomputable def alpha (t m scale r : ℝ) : ℝ :=
  alphaFromSiteFraction Real.log (siteFraction Real.sqrt (coupling t m scale r))

noncomputable def pressure (t m scale r : ℝ) : ℝ :=
  pressureFromAlphaSlope t r
    (alphaSlopeFromCoupling (siteFraction Real.sqrt (coupling t m scale r)) (couplingSlope t m scale r))

theorem alpha_hasDerivAt (t m scale r : ℝ) (hk : 0 ≤ coupling t m scale r) :
    HasDerivAt (alpha t m scale)
      (alphaSlopeFromCoupling (siteFraction Real.sqrt (coupling t m scale r)) (couplingSlope t m scale r)) r := by
  convert (alphaFromCoupling_hasDerivAt hk).comp r (coupling_hasDerivAt t m scale r) using 1
  · rfl
  · unfold alphaSlopeFromCoupling
    ring

/-- The association pressure evaluated by the numerical path is T* r² times the Helmholtz slope. -/
theorem pressure_fromHelmholtz (t m scale r : ℝ) (hk : 0 ≤ coupling t m scale r) :
    pressure t m scale r = t * r ^ 2 * deriv (alpha t m scale) r := by
  rw [(alpha_hasDerivAt t m scale r hk).deriv]
  rfl

theorem alpha_at_zero_density (t m scale : ℝ) : alpha t m scale 0 = 0 := by
  simp [alpha, coupling, couplingFromIntegral, siteFraction_zero, alphaFromSiteFraction]

theorem pressure_at_zero_density (t m scale : ℝ) : pressure t m scale 0 = 0 := by
  simp [pressure, pressureFromAlphaSlope]

theorem alpha_at_zero_scale (t m r : ℝ) : alpha t m 0 r = 0 := by
  simp [alpha, coupling, couplingFromIntegral, siteFraction_zero, alphaFromSiteFraction]

theorem pressure_at_zero_scale (t m r : ℝ) : pressure t m 0 r = 0 := by
  simp [pressure, pressureFromAlphaSlope, alphaSlopeFromCoupling, couplingSlope, couplingSlopeFromIntegral]

end LeanSAFT.Association
