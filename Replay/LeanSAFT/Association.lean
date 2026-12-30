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

-- Exact rational coefficients of I(1.3225, s) in ascending powers of s.
private def ethanolIntegralCoefficients : List ℚ :=
  [21878341831384292011 / 4915200000000000000000000,
    975213803970753863 / 491520000000000000000000,
    31595217989573869 / 6144000000000000000000,
    -87542317017587117 / 3276800000000000000000,
    692958387444223183 / 19660800000000000000000]

private theorem ethanolIntegral_eq (s : ℝ) :
    PolynomialCertificate.eval ethanolIntegralCoefficients s = bondingIntegral 1.3225 s := by
  norm_num [ethanolIntegralCoefficients, PolynomialCertificate.eval, bondingIntegral,
    integralFromCoefficients, bondingCoefficients, JZG.densitySeries]
  ring

/-- The bonding integral stays positive between vacuum and the densest ethanol benchmark. -/
theorem ethanol_bonding_integral_positive {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.90) :
    0 < bondingIntegral 1.3225 s := by
  rw [← ethanolIntegral_eq]
  exact PolynomialCertificate.pos_of_transform (a := 0) (b := 0.901)
    (by decide) (by decide +kernel) (by simpa using hs.1) (hs.2.trans_lt (by norm_num))

/-- The ethanol bonding integral is positive through the JZG segment-density cutoff. -/
theorem ethanol_bonding_integral_positive_jzg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1.25) :
    0 < bondingIntegral 1.3225 s := by
  rcases le_or_gt s 0.90 with h | h
  · exact ethanol_bonding_integral_positive ⟨hs.1, h⟩
  · rw [← ethanolIntegral_eq]
    exact PolynomialCertificate.pos_of_transform (a := 0.90) (b := 1.251)
      (by decide) (by decide +kernel) (by simpa using h.le) (hs.2.trans_lt (by norm_num))

local notation "ethanolScale" =>
  couplingScale Real.exp Real.pi (1.3225 : ℝ) (3387 / 234.8) (2641 / 3.635 ^ 3)

theorem ethanol_coupling_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (0.90 / 1.74)) :
    0 ≤ coupling 1.3225 1.74 ethanolScale r := by
  have hs : 1.74 * r ∈ Set.Icc (0 : ℝ) 0.90 := by
    refine ⟨mul_nonneg (by norm_num) hr.1, ?_⟩
    exact (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans (by norm_num)
  have hScale : 0 ≤ ethanolScale := by
    unfold couplingScale
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by norm_num))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num)))
  exact mul_nonneg (mul_nonneg hScale hr.1) (ethanol_bonding_integral_positive hs).le

/-- Uniqueness at every ethanol density in the fixed-temperature benchmark range. -/
theorem ethanol_unique_sites {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (0.90 / 1.74)) :
    ∃! x, PhysicalSites (coupling 1.3225 1.74 ethanolScale r) x :=
  existsUnique_physical_sites (ethanol_coupling_nonneg hr)

/-- Physical site fractions exist throughout the full ethanol density interval at this temperature. -/
theorem ethanol_coupling_nonneg_jzg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1.25 / 1.74)) :
    0 ≤ coupling 1.3225 1.74 ethanolScale r := by
  have hs : 1.74 * r ∈ Set.Icc (0 : ℝ) 1.25 := by
    refine ⟨mul_nonneg (by norm_num) hr.1, ?_⟩
    exact (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans (by norm_num)
  have hScale : 0 ≤ ethanolScale := by
    unfold couplingScale
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by norm_num))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num)))
  exact mul_nonneg (mul_nonneg hScale hr.1) (ethanol_bonding_integral_positive_jzg hs).le

/-- Uniqueness throughout the ethanol JZG density interval at the benchmark temperature. -/
theorem ethanol_unique_sites_jzg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1.25 / 1.74)) :
    ∃! x, PhysicalSites (coupling 1.3225 1.74 ethanolScale r) x :=
  existsUnique_physical_sites (ethanol_coupling_nonneg_jzg hr)

end LeanSAFT.Association
