module

public import LeanSAFT.NButaneJZGPressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

namespace LeanSAFT.SoftSAFT.NButane.saturation.jzg

open BracketChecker

local notation "P" => pressure (1.3225 : ℝ) 2.134
local notation "G" => gibbsAtPressure (1.3225 : ℝ) 2.134
local notation "pLow" => (0.0069063 : ℝ)
local notation "pHigh" => (0.0069064 : ℝ)

-- The JZG ceiling is expressed in segment density. Include the dilute limit.
local notation "densityCeiling" => ((1.25 : ℝ) / 2.134)

private theorem sqrt_bounds : Real.sqrt 1.3225 ∈ Set.Icc 1.149999999999999 1.150000000000001 :=
  sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem vapor_lo_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.005) ^ 2)) ∈ Set.Icc 0.99965851162042 0.99965851162045 := by
  check_damping

private theorem vapor_hi_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.0065) ^ 2)) ∈ Set.Icc 0.99942295263289 0.99942295263293 := by
  check_damping

private theorem middle_lo_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.07329) ^ 2)) ∈ Set.Icc 0.92924422266491 0.92924422266496 := by
  check_damping

private theorem middle_hi_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.07331) ^ 2)) ∈ Set.Icc 0.92920700104908 0.92920700104913 := by
  check_damping

private theorem liquid_lo_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.33149) ^ 2)) ∈ Set.Icc 0.22285301800781 0.22285301800787 := by
  check_damping

private theorem liquid_hi_damping :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.33152) ^ 2)) ∈ Set.Icc 0.22279246845606 0.22279246845612 := by
  check_damping

private theorem contact_subinterval {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0.586)
    (hr : r ∈ Set.Icc a b) : 0 < Chain.contact 1.3225 (2.134 * r) :=
  contact_on r ⟨ha.trans hr.1, hr.2.trans hb⟩

private theorem continuousOn_pressure {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0.586) :
    ContinuousOn P (Set.Icc a b) :=
  fun r hr => (pressure_hasDerivAt 1.3225 2.134 r
    (contact_subinterval ha hb hr)).continuousAt.continuousWithinAt

private theorem strictMonoOn_of_cleared_slope {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0.586)
    (hSlope : ∀ r ∈ Set.Icc a b, 0 < bracketSlope 1.3225 2.134 r) :
    StrictMonoOn P (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_pressure ha hb)
    (fun r hr => (bracketSlope_pos_iff (contact_subinterval ha hb (interior_subset hr))).mp
      (hSlope r (interior_subset hr)))

private theorem vapor_increasing : StrictMonoOn P (Set.Icc (0.005 : ℝ) 0.0065) := by
  apply strictMonoOn_of_cleared_slope (by norm_num) (by norm_num)
  check_density_slope using sqrt_bounds, vapor_lo_damping, vapor_hi_damping

private theorem middle_decreasing : StrictAntiOn P (Set.Icc (0.07329 : ℝ) 0.07331) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_pressure (by norm_num) (by norm_num))
  intro r hr
  have h := interior_subset hr
  apply (bracketSlope_neg_iff (contact_subinterval (by norm_num) (by norm_num) h)).mp
  have hDamp := damping_mem_on (by norm_num) (by norm_num) h middle_lo_damping middle_hi_damping
  refine bracketSlope_neg_of_damping hDamp ?_
  intro damp hDamping
  have hSqrt := sqrt_bounds
  norm_num at hSqrt
  simp only [← Set.mem_Icc] at hSqrt
  check_eos_interval

private theorem liquid_increasing : StrictMonoOn P (Set.Icc (0.33149 : ℝ) 0.33152) := by
  apply strictMonoOn_of_cleared_slope (by norm_num) (by norm_num)
  check_density_slope using sqrt_bounds, liquid_lo_damping, liquid_hi_damping

private theorem middle_exists {p : ℝ} (hp : p ∈ Set.Icc pLow pHigh) :
    ∃ u ∈ Set.Icc (0.07329 : ℝ) 0.07331, P u = p := by
  have hLow := above_vapor 0.07329 (by norm_num [Set.mem_Icc])
  have hHigh := below_middle 0.07331 (by norm_num [Set.mem_Icc])
  exact intermediate_value_Icc' (by norm_num)
    (continuousOn_pressure (by norm_num) (by norm_num))
    ⟨hHigh.le.trans hp.1, hp.2.trans hLow.le⟩

private theorem pressure_root_regions {p r : ℝ} (hp : p ∈ Set.Icc pLow pHigh)
    (hr : r ∈ Set.Icc (0 : ℝ) densityCeiling) (hP : P r = p) :
    r ∈ Set.Icc (0.005 : ℝ) 0.0065 ∨ r ∈ Set.Icc (0.07329 : ℝ) 0.07331 ∨
      r ∈ Set.Icc (0.33149 : ℝ) 0.33152 := by
  have hMax : r ≤ (0.586 : ℝ) := hr.2.trans (by norm_num)
  rcases le_or_gt r 0.005 with h | hDilute
  · exact False.elim ((below_dilute r ⟨hr.1, h⟩).not_ge (hp.1.trans_eq hP.symm))
  rcases le_or_gt r 0.0065 with h | hVapor
  · exact Or.inl ⟨hDilute.le, h⟩
  rcases le_or_gt r 0.07329 with h | hGap
  · exact False.elim ((above_vapor r ⟨hVapor.le, h⟩).not_ge (hP.le.trans hp.2))
  rcases le_or_gt r 0.07331 with h | hMiddle
  · exact Or.inr (Or.inl ⟨hGap.le, h⟩)
  rcases le_or_gt r 0.33149 with h | hGap
  · exact False.elim ((below_middle r ⟨hMiddle.le, h⟩).not_ge (hp.1.trans_eq hP.symm))
  rcases le_or_gt r 0.33152 with h | hLiquid
  · exact Or.inr (Or.inr ⟨hGap.le, h⟩)
  exact False.elim ((above_liquid r ⟨hLiquid.le, hMax⟩).not_ge (hP.le.trans hp.2))

private theorem vapor_gibbs_lt_middle {p v u : ℝ} (hp : p ∈ Set.Icc pLow pHigh)
    (hv : v ∈ Set.Icc (0.005 : ℝ) 0.0065) (hu : u ∈ Set.Icc (0.07329 : ℝ) 0.07331)
    (hV : P v = p) (hU : P u = p) : G p v < G p u := by
  have hVU : v < u := hv.2.trans_lt ((by norm_num : (0.0065 : ℝ) < 0.07329).trans_le hu.1)
  have hrPos (r : ℝ) (hr : r ∈ Set.Icc v u) : 0 < r :=
    (by norm_num : (0 : ℝ) < 0.005).trans_le (hv.1.trans hr.1)
  have hDeriv (r : ℝ) (hr : r ∈ Set.Icc v u) :
      HasDerivAt (G p) ((P r - p) / (1.3225 * r ^ 2)) r :=
    gibbsAtPressure_hasDerivAt _ _ _ _ (by norm_num) (hrPos r hr).ne'
      (contact_subinterval ((hrPos v ⟨le_rfl, hVU.le⟩).le) (hu.2.trans (by norm_num)) hr)
  have hIncreasing : StrictMonoOn (G p) (Set.Icc v u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc v u)
      (fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt) ?_
    intro r hrInterior
    have hr := interior_subset hrInterior
    rw [interior_Icc] at hrInterior
    have hrOpen : r ∈ Set.Ioo v u := hrInterior
    rw [(hDeriv r hr).deriv]
    apply div_pos ?_ (mul_pos (by norm_num) (pow_pos (hrPos r hr) 2))
    apply sub_pos.mpr
    rcases le_or_gt r 0.0065 with h | h
    · rw [← hV]
      exact vapor_increasing hv ⟨hv.1.trans hr.1, h⟩ hrOpen.1
    rcases le_or_gt r 0.07329 with hAbove | hMiddle
    · exact hp.2.trans_lt (above_vapor r ⟨h.le, hAbove⟩)
    · rw [← hU]
      exact middle_decreasing ⟨hMiddle.le, hr.2.trans hu.2⟩ hu hrOpen.2
  exact hIncreasing ⟨le_rfl, hVU.le⟩ ⟨hVU.le, le_rfl⟩ hVU

/-- At the certified coexistence pressure, the three roots below the JZG density ceiling
    are the vapor, the middle root, and the liquid. The vapor and liquid minimize Gibbs
    energy among these roots. -/
theorem saturation_min_gibbs :
    ∃ p ∈ Set.Icc pLow pHigh,
      ∃ v ∈ Set.Icc (0.005738312570 : ℝ) 0.005738404576,
        ∃ u ∈ Set.Icc (0.07329 : ℝ) 0.07331,
          ∃ l ∈ Set.Icc (0.331504237813 : ℝ) 0.331504245048,
            v < u ∧ u < l ∧ G p v = G p l ∧ G p v < G p u ∧
            (∀ r : ℝ, (r ∈ Set.Icc (0 : ℝ) densityCeiling ∧ P r = p) ↔
              r = v ∨ r = u ∨ r = l) ∧
            (∀ r ∈ Set.Icc (0 : ℝ) densityCeiling, P r = p → G p v ≤ G p r ∧ G p l ≤ G p r) := by
  obtain ⟨p, ⟨hp, v, hv, l, hl, hV, hL, hEq⟩, _⟩ := saturation_pressure
  obtain ⟨u, hu, hU⟩ := middle_exists hp
  have hvWide : v ∈ Set.Icc (0.005 : ℝ) 0.0065 :=
    ⟨(by norm_num : (0.005 : ℝ) ≤ 0.005738312570).trans hv.1, hv.2.trans (by norm_num)⟩
  have hlWide : l ∈ Set.Icc (0.33149 : ℝ) 0.33152 :=
    ⟨(by norm_num : (0.33149 : ℝ) ≤ 0.331504237813).trans hl.1, hl.2.trans (by norm_num)⟩
  have hVU : v < u := by linarith only [hvWide.2, hu.1]
  have hUL : u < l := by linarith only [hu.2, hlWide.1]
  have hGap := vapor_gibbs_lt_middle hp hvWide hu hV hU
  have hRoots (r : ℝ) : (r ∈ Set.Icc (0 : ℝ) densityCeiling ∧ P r = p) ↔
      r = v ∨ r = u ∨ r = l := by
    constructor
    · rintro ⟨hr, hP⟩
      rcases pressure_root_regions hp hr hP with hr | hr | hr
      · exact Or.inl (vapor_increasing.injOn hr hvWide (hP.trans hV.symm))
      · exact Or.inr (Or.inl (middle_decreasing.injOn hr hu (hP.trans hU.symm)))
      · exact Or.inr (Or.inr (liquid_increasing.injOn hr hlWide (hP.trans hL.symm)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by linarith only [hvWide.1], hvWide.2.trans (by norm_num)⟩, hV⟩
      · exact ⟨⟨by linarith only [hu.1], hu.2.trans (by norm_num)⟩, hU⟩
      · exact ⟨⟨by linarith only [hlWide.1], hlWide.2.trans (by norm_num)⟩, hL⟩
  refine ⟨p, hp, v, hv, u, hu, l, hl, hVU, hUL, hEq, hGap, hRoots, ?_⟩
  intro r hr hP
  rw [← hEq]
  rcases (hRoots r).mp ⟨hr, hP⟩ with rfl | rfl | rfl
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hGap.le, hGap.le⟩
  · exact ⟨hEq.le, hEq.le⟩

end LeanSAFT.SoftSAFT.NButane.saturation.jzg
