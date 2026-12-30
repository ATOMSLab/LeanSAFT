module

public import LeanSAFT.EthanolSaturation
import all LeanSAFT.EthanolSaturation
import all LeanSAFT.Association
public meta import LeanSAFT.PressureInterval
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import LeanSAFT.PressureInterval
import LeanSAFT.PressureBounds
import Mathlib.Tactic.Positivity

/-!
# Ethanol Gibbs stability through the JZG segment-density cutoff

This certificate uses the same 310.523 K isotherm, Pàmies ethanol parameters,
and reduced variables as `EthanolSaturation`. The density interval is
`0 ≤ r ≤ 1.25/m`, corresponding to the segment-density ceiling of the
Johnson–Zollweg–Gubbins reference simulation range.
-/

public section

namespace LeanSAFT.EthanolJZGStability

open SoftSAFT SoftSAFT.BracketChecker
open Inclusion Inclusion.IntervalDyadicReal

set_option maxRecDepth 4096
set_option maxHeartbeats 0

local notation "T" => (1.3225 : ℝ)
local notation "M" => (1.74 : ℝ)
local notation "S" => Association.couplingScale Real.exp Real.pi T (3387 / 234.8) (2641 / 3.635 ^ 3)
local notation "P" => AssociatingSoftSAFT.pressure T M S
local notation "G" => Coexistence.potential T (AssociatingSoftSAFT.helmholtz T M S)
local notation "K" => Association.coupling T M S
local notation "D" => fun r : ℝ => Real.sqrt (1 + 4 * K r)
local notation "X" => fun r : ℝ => Association.siteFraction Real.sqrt (K r)
local notation "g" => fun r : ℝ => Chain.contact T (M * r)
local notation "pLow" => (0.000230 : ℝ)
local notation "pHigh" => (0.000231 : ℝ)
local notation "rMax" => ((1.25 : ℝ) / M)
local notation "vLo" => (0.00015 : ℝ)
local notation "vHi" => (0.00025 : ℝ)
local notation "uLo" => (0.030 : ℝ)
local notation "uHi" => (0.040 : ℝ)
local notation "lLo" => (0.45 : ℝ)
local notation "lHi" => (0.55 : ℝ)

-- A constant enclosure stays fixed when the density interval is bisected.
@[expose] noncomputable def bondingScale : ℝ := S

@[inclusion_op interval_dyadic_real]
theorem bondingScale_mem :
    bondingScale ∈ (⟨(rat 37712271.6936 64).lb, (rat 37712271.6939 64).ub⟩ : Interval Dyadic) := by
  have h := EthanolSaturation.scale_bounds
  exact ⟨(ratCast_mem 37712271.6936 64).1.trans (WithBot.coe_le_coe.mpr (by exact_mod_cast h.1)),
    (WithTop.coe_le_coe.mpr (by exact_mod_cast h.2)).trans (ratCast_mem 37712271.6939 64).2⟩

private def contactCoeffs : List ℚ :=
  1 :: Chain.contactCoefficients (1 / (1.3225 : ℚ))

private theorem contact_eq (r : ℝ) :
    PolynomialCertificate.eval contactCoeffs (M * r) = g r := by
  norm_num [contactCoeffs, PolynomialCertificate.eval, contact_eq_polynomial,
    Chain.contactFromCoefficients, Chain.contactCoefficients, JZG.densitySeries]
  ring

/-- The contact stays in the domain of its logarithm over the entire interval. -/
theorem contact_positive {r : ℝ} (hr : r ∈ Set.Icc 0 rMax) : 0 < g r := by
  rw [← contact_eq]
  refine PolynomialCertificate.pos_of_transform (a := 0) (b := 1.251)
    (by decide) (by decide +kernel)
    (by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ M) hr.1) ?_
  calc
    M * r ≤ M * rMax := mul_le_mul_of_nonneg_left hr.2 (by norm_num)
    _ < (1.251 : ℝ) := by norm_num

private theorem pressure_derivative {r : ℝ} (hr : r ∈ Set.Icc 0 rMax) :
    HasDerivAt P (SoftSAFT.pressureSlope T M r +
      AssociatingSoftSAFT.associationPressureSlope T r (X r) (D r)
        (Association.couplingSlope T M S r) (AssociatingSoftSAFT.couplingCurvature T M S r)) r :=
  EthanolSaturation.pressure_deriv (contact_positive hr) (Association.ethanol_coupling_nonneg_jzg hr)

private theorem cleared_slope_eq {r : ℝ} (hr : r ∈ Set.Icc 0 rMax) :
    EthanolSaturation.slope r (X r) (D r) = deriv P r * (D r * (g r) ^ 2) := by
  have hd : 0 < D r := Real.sqrt_pos.2 (by linarith [Association.ethanol_coupling_nonneg_jzg hr])
  unfold EthanolSaturation.slope
  rw [bracketSlope_eq _ _ _ (contact_positive hr), (pressure_derivative hr).deriv]
  unfold AssociatingSoftSAFT.associationPressureSlope
  field_simp [hd.ne']
  ring

private theorem cleared_slope_factor_pos {r : ℝ} (hr : r ∈ Set.Icc 0 rMax) :
    0 < D r * (g r) ^ 2 :=
  mul_pos (Real.sqrt_pos.2 (by linarith [Association.ethanol_coupling_nonneg_jzg hr]))
    (pow_pos (contact_positive hr) 2)

private theorem less_of_residual {p r : ℝ} (hr : r ∈ Set.Icc 0 rMax)
    (h : EthanolSaturation.residual p r (X r) < 0) : P r < p := by
  rw [EthanolSaturation.residual_eq _ _ (contact_positive hr)] at h
  exact sub_neg.mp (neg_of_mul_neg_left h (contact_positive hr).le)

private theorem greater_of_residual {p r : ℝ} (hr : r ∈ Set.Icc 0 rMax)
    (h : 0 < EthanolSaturation.residual p r (X r)) : p < P r := by
  rw [EthanolSaturation.residual_eq _ _ (contact_positive hr)] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (contact_positive hr)).mp h)

private theorem pressure_increasing {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ rMax)
    (hs : ∀ r ∈ Set.Icc lo hi, 0 < EthanolSaturation.slope r (X r) (D r)) :
    StrictMonoOn P (Set.Icc lo hi) := by
  have domain (r : ℝ) (hr : r ∈ Set.Icc lo hi) : r ∈ Set.Icc 0 rMax :=
    ⟨hlo.trans hr.1, hr.2.trans hhi⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r hr => (pressure_derivative (domain r hr)).continuousAt.continuousWithinAt)
  intro r hr
  have h := hs r (interior_subset hr)
  have hd := domain r (interior_subset hr)
  rw [cleared_slope_eq hd] at h
  exact (mul_pos_iff_of_pos_right (cleared_slope_factor_pos hd)).mp h

private theorem pressure_decreasing {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ rMax)
    (hs : ∀ r ∈ Set.Icc lo hi, EthanolSaturation.slope r (X r) (D r) < 0) :
    StrictAntiOn P (Set.Icc lo hi) := by
  have domain (r : ℝ) (hr : r ∈ Set.Icc lo hi) : r ∈ Set.Icc 0 rMax :=
    ⟨hlo.trans hr.1, hr.2.trans hhi⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr => (pressure_derivative (domain r hr)).continuousAt.continuousWithinAt)
  intro r hr
  have h := hs r (interior_subset hr)
  have hd := domain r (interior_subset hr)
  rw [cleared_slope_eq hd] at h
  exact neg_of_mul_neg_left h (cleared_slope_factor_pos hd).le

private theorem scale_eq : S = bondingScale := rfl

private theorem siteFraction_eq (k : ℝ) :
    Association.siteFraction Real.sqrt k =
      2 * PressureInterval.positiveReciprocal (1 + Real.sqrt (1 + 4 * k)) := by
  simp only [Association.siteFraction, PressureInterval.positiveReciprocal, div_eq_mul_inv]

private theorem sqrt_529 : Real.sqrt (529 : ℝ) = 23 := by
  have h : Real.sqrt (529 : ℝ) ∈ Set.Icc 23 23 :=
    sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_antisymm h.2 h.1

private theorem sqrt_400 : Real.sqrt (400 : ℝ) = 20 := by
  have h : Real.sqrt (400 : ℝ) ∈ Set.Icc 20 20 :=
    sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_antisymm h.2 h.1

private theorem bondingCoefficients_fixed :
    Association.bondingCoefficients (529 / 400 : ℝ) =
      [21878341831384292011 / 128000000000000000000,
        975213803970753863 / 12800000000000000000,
        31595217989573869 / 160000000000000000,
        -262626951052761351 / 256000000000000000,
        692958387444223183 / 512000000000000000] := by
  norm_num [Association.bondingCoefficients, JZG.densitySeries]

-- Compile the exact dyadic checks because replaying all subdivisions in the kernel is costly.
-- The analytic transfer lemmas still carry the resulting signs to the real-valued model.
local macro "check_ethanol_interval" " depth " levels:num : tactic => do
  let prec := Lean.mkIdent `prec
  let binSplit := Lean.mkIdent `binSplit
  `(tactic| (
    simp only [EthanolSaturation.residual, EthanolSaturation.slope, scale_eq]
    all_goals norm_num [bracketResidual, bracketSlope, bracketSlopeWithDamping,
      referenceSlope, seriesSlope, residualPressure_eq_series,
      JZG.residualPressureFromCoefficients, JZG.damping, JZG.polynomialCoefficients,
      JZG.dampedCoefficients, JZG.densitySeries, contact_eq_polynomial,
      contactSlope_eq_polynomial, contactCurvature_eq_polynomial, Chain.contactFromCoefficients,
      Chain.contactCoefficients, Chain.contactDerivative, Chain.differentiatedCoefficients,
      siteFraction_eq, Association.coupling, Association.couplingFromIntegral,
      Association.couplingSlope, Association.couplingSlopeFromIntegral,
      Association.bondingIntegral, Association.integralFromCoefficients,
      Association.bondingIntegralSlope, Association.integralSlopeFromCoefficients,
      AssociatingSoftSAFT.couplingCurvature, AssociatingSoftSAFT.bondingIntegralCurvature,
      EthanolSaturation.sqrt_exact]
    all_goals simp only [div_eq_mul_inv]
    all_goals norm_num [bondingCoefficients_fixed, JZG.densitySeries,
      Chain.differentiatedCoefficients, seriesSlope, sqrt_529, sqrt_400]
    all_goals dyadic_interval +native [$prec:ident := 64, $binSplit:ident := $levels]))

private theorem below_vapor : ∀ r ∈ Set.Icc 0 vLo, P r < pLow := by
  intro r hr
  apply less_of_residual ⟨hr.1, hr.2.trans (by norm_num)⟩
  check_ethanol_interval depth 0

private theorem vapor_increasing : StrictMonoOn P (Set.Icc vLo vHi) := by
  apply pressure_increasing (by norm_num) (by norm_num)
  intro r hr
  check_ethanol_interval depth 0

private theorem middle_decreasing : StrictAntiOn P (Set.Icc uLo uHi) := by
  apply pressure_decreasing (by norm_num) (by norm_num)
  intro r hr
  check_ethanol_interval depth 6

private theorem liquid_increasing : StrictMonoOn P (Set.Icc lLo lHi) := by
  apply pressure_increasing (by norm_num) (by norm_num)
  apply on_Icc_join (p := fun r => 0 < EthanolSaturation.slope r (X r) (D r)) (mid := 0.48)
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.slope r (X r) (D r)) (mid := 0.46)
    · intro r hr
      check_ethanol_interval depth 7
    · intro r hr
      check_ethanol_interval depth 8
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.slope r (X r) (D r)) (mid := 0.5)
    · intro r hr
      check_ethanol_interval depth 7
    · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.slope r (X r) (D r)) (mid := 0.52)
      · intro r hr
        check_ethanol_interval depth 7
      · intro r hr
        check_ethanol_interval depth 7

private theorem above_between : ∀ r ∈ Set.Icc vHi uLo, pHigh < P r := by
  suffices signs : ∀ r ∈ Set.Icc vHi uLo, 0 < EthanolSaturation.residual pHigh r (X r) from
    fun r hr => greater_of_residual ⟨(by norm_num : (0 : ℝ) ≤ vHi).trans hr.1, hr.2.trans (by norm_num)⟩ (signs r hr)
  apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.012)
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.001)
    · intro r hr
      check_ethanol_interval depth 2
    · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.004)
      · intro r hr
        check_ethanol_interval depth 2
      · intro r hr
        check_ethanol_interval depth 3
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.025)
    · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.02)
      · intro r hr
        check_ethanol_interval depth 5
      · intro r hr
        check_ethanol_interval depth 5
    · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.028)
      · intro r hr
        check_ethanol_interval depth 5
      · intro r hr
        check_ethanol_interval depth 6

private theorem below_between : ∀ r ∈ Set.Icc uHi lLo, P r < pLow := by
  suffices signs : ∀ r ∈ Set.Icc uHi lLo, EthanolSaturation.residual pLow r (X r) < 0 from
    fun r hr => less_of_residual ⟨(by norm_num : (0 : ℝ) ≤ uHi).trans hr.1, hr.2.trans (by norm_num)⟩ (signs r hr)
  apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.2)
  · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.07)
    · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.05)
      · intro r hr
        check_ethanol_interval depth 7
      · intro r hr
        check_ethanol_interval depth 7
    · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.1)
      · intro r hr
        check_ethanol_interval depth 7
      · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.15)
        · intro r hr
          check_ethanol_interval depth 8
        · intro r hr
          check_ethanol_interval depth 8
  · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.3)
    · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.25)
      · intro r hr
        check_ethanol_interval depth 8
      · intro r hr
        check_ethanol_interval depth 8
    · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.35)
      · intro r hr
        check_ethanol_interval depth 9
      · apply on_Icc_join (p := fun r => EthanolSaturation.residual pLow r (X r) < 0) (mid := 0.4)
        · intro r hr
          check_ethanol_interval depth 9
        · intro r hr
          check_ethanol_interval depth 10

private theorem above_liquid : ∀ r ∈ Set.Icc lHi rMax, pHigh < P r := by
  suffices signs : ∀ r ∈ Set.Icc lHi rMax, 0 < EthanolSaturation.residual pHigh r (X r) from
    fun r hr => greater_of_residual ⟨(by norm_num : (0 : ℝ) ≤ lHi).trans hr.1, hr.2⟩ (signs r hr)
  apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.6)
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.57)
    · intro r hr
      check_ethanol_interval depth 7
    · intro r hr
      check_ethanol_interval depth 8
  · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.64)
    · intro r hr
      check_ethanol_interval depth 7
    · apply on_Icc_join (p := fun r => 0 < EthanolSaturation.residual pHigh r (X r)) (mid := 0.68)
      · intro r hr
        check_ethanol_interval depth 7
      · intro r hr
        have hBound : r ∈ Set.Icc (0.68 : ℝ) 0.719 := ⟨hr.1, hr.2.trans (by norm_num)⟩
        clear hr
        check_ethanol_interval depth 7

private theorem root_window {pressure r : ℝ} (hp : pressure ∈ Set.Icc pLow pHigh)
    (hr : r ∈ Set.Icc 0 rMax) (hP : P r = pressure) :
    r ∈ Set.Icc vLo vHi ∨ r ∈ Set.Icc uLo uHi ∨ r ∈ Set.Icc lLo lHi := by
  rcases le_or_gt r vLo with h | h
  · exact False.elim ((below_vapor r ⟨hr.1, h⟩).not_ge (hp.1.trans_eq hP.symm))
  rcases le_or_gt r vHi with h' | h'
  · exact Or.inl ⟨h.le, h'⟩
  rcases le_or_gt r uLo with h | h
  · exact False.elim ((above_between r ⟨h'.le, h⟩).not_ge (hP.le.trans hp.2))
  rcases le_or_gt r uHi with h' | h'
  · exact Or.inr (Or.inl ⟨h.le, h'⟩)
  rcases le_or_gt r lLo with h | h
  · exact False.elim ((below_between r ⟨h'.le, h⟩).not_ge (hp.1.trans_eq hP.symm))
  rcases le_or_gt r lHi with h' | h'
  · exact Or.inr (Or.inr ⟨h.le, h'⟩)
  exact False.elim ((above_liquid r ⟨h'.le, hr.2⟩).not_ge (hP.le.trans hp.2))

private theorem middle_exists {pressure : ℝ} (hp : pressure ∈ Set.Icc pLow pHigh) :
    ∃ middle ∈ Set.Icc uLo uHi, P middle = pressure := by
  apply intermediate_value_Icc' (by norm_num : uLo ≤ uHi)
  · intro r hr
    have hd : r ∈ Set.Icc 0 rMax := ⟨(by norm_num : (0 : ℝ) ≤ uLo).trans hr.1,
      hr.2.trans (by norm_num)⟩
    exact (pressure_derivative hd).continuousAt.continuousWithinAt
  · exact ⟨(below_between _ ⟨le_rfl, by norm_num⟩).le.trans hp.1,
      hp.2.trans (above_between _ ⟨by norm_num, le_rfl⟩).le⟩

private theorem middle_gibbs_higher {pressure vapor middle : ℝ}
    (hp : pressure ∈ Set.Icc pLow pHigh) (hv : vapor ∈ Set.Icc vLo vHi)
    (hu : middle ∈ Set.Icc uLo uHi) (hvP : P vapor = pressure)
    (huP : P middle = pressure) : G pressure vapor < G pressure middle := by
  have huv : vapor < middle := hv.2.trans_lt ((by norm_num : vHi < uLo).trans_le hu.1)
  have positive (r : ℝ) (hr : r ∈ Set.Icc vapor middle) : 0 < r :=
    (by norm_num : (0 : ℝ) < vLo).trans_le (hv.1.trans hr.1)
  have derivative (r : ℝ) (hr : r ∈ Set.Icc vapor middle) :
      HasDerivAt (G pressure) ((P r - pressure) / (T * r ^ 2)) r := by
    have hd : r ∈ Set.Icc 0 rMax := ⟨(positive r hr).le, hr.2.trans (hu.2.trans (by norm_num))⟩
    exact AssociatingSoftSAFT.potential_hasDerivAt T M S pressure r (by norm_num)
      (positive r hr).ne' (contact_positive hd) (Association.ethanol_coupling_nonneg_jzg hd)
  have increasing : StrictMonoOn (G pressure) (Set.Icc vapor middle) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (derivative r hr).continuousAt.continuousWithinAt)
    intro r hr
    have hclosed := interior_subset hr
    rw [interior_Icc] at hr
    rw [(derivative r hclosed).deriv]
    refine div_pos (sub_pos.mpr ?_) (mul_pos (by norm_num) (pow_pos (positive r hclosed) 2))
    rcases le_or_gt r vHi with h | h
    · rw [← hvP]
      exact vapor_increasing hv ⟨hv.1.trans hr.1.le, h⟩ hr.1
    rcases le_or_gt r uLo with h' | h'
    · exact hp.2.trans_lt (above_between r ⟨h.le, h'⟩)
    · rw [← huP]
      exact middle_decreasing ⟨h'.le, hr.2.le.trans hu.2⟩ hu hr.2
  exact increasing ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv

/-- The coexistence pair is the Gibbs minimum among all pressure roots through
    the JZG cutoff. The only other root lies on the falling branch. -/
@[expose] def FullJZGCoexistenceAt (pressure vapor liquid : ℝ) : Prop :=
  EthanolSaturation.TwoBranchCoexistenceAt pressure vapor liquid ∧
    ∃ middle ∈ Set.Icc uLo uHi,
      vapor < middle ∧ middle < liquid ∧ G pressure vapor < G pressure middle ∧
      (∀ r : ℝ, (r ∈ Set.Icc 0 rMax ∧ P r = pressure) ↔ r = vapor ∨ r = middle ∨ r = liquid) ∧
      ∀ r ∈ Set.Icc 0 rMax, P r = pressure →
        G pressure vapor ≤ G pressure r ∧ G pressure liquid ≤ G pressure r

/-- Upgrade the two-branch result to Gibbs stability among every root in the JZG range. -/
theorem fullJZG_of_twoBranch {pressure vapor liquid : ℝ}
    (h : EthanolSaturation.TwoBranchCoexistenceAt pressure vapor liquid) :
    FullJZGCoexistenceAt pressure vapor liquid := by
  obtain ⟨hp, hv, hl, hvP, hlP, hG⟩ := h
  have hvw : vapor ∈ Set.Icc vLo vHi :=
    ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  have hlw : liquid ∈ Set.Icc lLo lHi :=
    ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  obtain ⟨middle, hu, huP⟩ := middle_exists hp
  have hvu := hvw.2.trans_lt ((by norm_num : vHi < uLo).trans_le hu.1)
  have hul := hu.2.trans_lt ((by norm_num : uHi < lLo).trans_le hlw.1)
  have hGap := middle_gibbs_higher hp hvw hu hvP huP
  have roots (r : ℝ) : (r ∈ Set.Icc 0 rMax ∧ P r = pressure) ↔ r = vapor ∨ r = middle ∨ r = liquid := by
    constructor
    · rintro ⟨hr, hP⟩
      rcases root_window hp hr hP with hr | hr | hr
      · exact Or.inl (vapor_increasing.injOn hr hvw (hP.trans hvP.symm))
      · exact Or.inr (Or.inl (middle_decreasing.injOn hr hu (hP.trans huP.symm)))
      · exact Or.inr (Or.inr (liquid_increasing.injOn hr hlw (hP.trans hlP.symm)))
    · have h0 := (by norm_num : (0 : ℝ) ≤ vLo).trans hvw.1
      have hmax := hlw.2.trans (by norm_num : lHi ≤ rMax)
      rintro (rfl | rfl | rfl)
      · exact ⟨⟨h0, hvu.le.trans (hul.le.trans hmax)⟩, hvP⟩
      · exact ⟨⟨h0.trans hvu.le, hul.le.trans hmax⟩, huP⟩
      · exact ⟨⟨h0.trans (hvu.le.trans hul.le), hmax⟩, hlP⟩
  refine ⟨⟨hp, hv, hl, hvP, hlP, hG⟩, middle, hu, hvu, hul, hGap, roots, ?_⟩
  intro r hr hP
  rw [← hG]
  rcases (roots r).mp ⟨hr, hP⟩ with rfl | rfl | rfl
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hGap.le, hGap.le⟩
  · exact ⟨hG.le, hG.le⟩

/-- A unique coexistence pressure in the certified bracket with no lower-Gibbs
    pressure root anywhere in the JZG density interval. -/
theorem saturation_min_gibbs :
    ∃! pressure, ∃ vapor liquid, FullJZGCoexistenceAt pressure vapor liquid := by
  apply (existsUnique_congr (fun pressure => ?_)).mp
    EthanolSaturation.existsUnique_twoBranchCoexistence_pressure
  constructor
  · rintro ⟨vapor, liquid, h⟩
    exact ⟨vapor, liquid, fullJZG_of_twoBranch h⟩
  · rintro ⟨vapor, liquid, h⟩
    exact ⟨vapor, liquid, h.1⟩

end LeanSAFT.EthanolJZGStability
