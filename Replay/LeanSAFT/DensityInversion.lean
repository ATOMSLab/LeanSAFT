module

public import LeanSAFT.SoftSAFT
import all LeanSAFT.SoftSAFT
import all LeanSAFT.LennardJones
import all LeanSAFT.Chain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

public section

namespace LeanSAFT.SoftSAFT

private theorem continuous_densitySeries (a : List ℝ) (step power : Nat) :
    Continuous (fun x : ℝ => JZG.densitySeries x step a power) := by
  induction a generalizing power with
  | nil => simpa [JZG.densitySeries] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons head tail ih =>
    simp only [JZG.densitySeries]
    exact (continuous_const.mul (continuous_id.pow power)).add (ih (power + step))

private theorem continuous_referencePressure (temperature : ℝ) :
    Continuous (JZG.residualPressure temperature) := by
  unfold JZG.residualPressure JZG.residualPressureFromCoefficients
  have hDamp : Continuous (JZG.damping Real.exp : ℝ → ℝ) := by
    unfold JZG.damping
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg
  exact (continuous_densitySeries _ 1 2).add (hDamp.mul (continuous_densitySeries _ 2 3))

/-- Existence from a pressure bracket on which the raw contact fit is positive.
    The result concerns the encoded EOS, without a phase selection assumption. -/
theorem exists_density_in_bracket (temperature segments target lo hi : ℝ)
    (hOrdered : lo ≤ hi)
    (hDomain : ∀ r ∈ Set.Icc lo hi, 0 < Chain.contact temperature (segments * r))
    (hLower : pressure temperature segments lo ≤ target)
    (hUpper : target ≤ pressure temperature segments hi) :
    ∃ r ∈ Set.Icc lo hi, pressure temperature segments r = target := by
  have hContinuous : ContinuousOn (pressure temperature segments) (Set.Icc lo hi) := by
    intro r hr
    have hIdeal : Continuous (fun x : ℝ => x * temperature) := continuous_id.mul continuous_const
    have hReference : Continuous (fun x : ℝ => JZG.residualPressure temperature (segments * x)) :=
      (continuous_referencePressure temperature).comp (continuous_const.mul continuous_id)
    have hChain := (Chain.pressureContribution_hasDerivAt temperature segments r
      (hDomain r hr)).continuousAt
    unfold pressure pressureFromParts
    exact (hIdeal.continuousAt.add hReference.continuousAt |>.add hChain).continuousWithinAt
  exact intermediate_value_Icc hOrdered hContinuous ⟨hLower, hUpper⟩

namespace NButane

private theorem sqrt_two_bounds :
    1.414213562373095 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.414213562373096 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num) |>.le
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num) |>.le

-- The decimal bounds below are checked against Mathlib's Taylor remainder
-- theorem. Decimal literals denote exact rationals throughout this proof.
set_option maxHeartbeats 2000000 in
private theorem exp_at_lower_bounds :
    0.424160901985 ≤ Real.exp (-(3 * (2.134 * 0.25055212) ^ 2)) ∧
      Real.exp (-(3 * (2.134 * 0.25055212) ^ 2)) ≤ 0.424160901989 := by
  have h := abs_le.mp (Real.exp_bound (x := -(3 * ((2.134 : ℝ) * 0.25055212) ^ 2))
    (n := 14) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxHeartbeats 2000000 in
private theorem exp_at_upper_bounds :
    0.424160843908 ≤ Real.exp (-(3 * (2.134 * 0.25055214) ^ 2)) ∧
      Real.exp (-(3 * (2.134 * 0.25055214) ^ 2)) ≤ 0.424160843912 := by
  have h := abs_le.mp (Real.exp_bound (x := -(3 * ((2.134 : ℝ) * 0.25055214) ^ 2))
    (n := 14) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxHeartbeats 2000000 in
private theorem lower_pressure_lt_target : pressure 2 2.134 0.25055212 < 0.37 := by
  have hExp := exp_at_lower_bounds
  norm_num at hExp
  norm_num [pressure, pressureFromParts, JZG.residualPressure,
    JZG.residualPressureFromCoefficients, JZG.damping, JZG.polynomialCoefficients,
    JZG.dampedCoefficients, JZG.densitySeries, Chain.pressureContribution,
    Chain.compressibilityContribution, Chain.contact, Chain.contactSlope,
    Chain.contactFromCoefficients, Chain.contactCoefficients, Chain.contactDerivative,
    Chain.differentiatedCoefficients]
  linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2, hExp.1, hExp.2]

set_option maxHeartbeats 2000000 in
private theorem target_lt_upper_pressure : 0.37 < pressure 2 2.134 0.25055214 := by
  have hExp := exp_at_upper_bounds
  norm_num at hExp
  norm_num [pressure, pressureFromParts, JZG.residualPressure,
    JZG.residualPressureFromCoefficients, JZG.damping, JZG.polynomialCoefficients,
    JZG.dampedCoefficients, JZG.densitySeries, Chain.pressureContribution,
    Chain.compressibilityContribution, Chain.contact, Chain.contactSlope,
    Chain.contactFromCoefficients, Chain.contactCoefficients, Chain.contactDerivative,
    Chain.differentiatedCoefficients]
  linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2, hExp.1, hExp.2]

private theorem contact_positive {r : ℝ} (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    0 < Chain.contact 2 (2.134 * r) := by
  have hZero : 0 ≤ (2.134 : ℝ) * r :=
    mul_nonneg (by norm_num) (le_trans (by norm_num) hr.1)
  have hOne : (2.134 : ℝ) * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans (by norm_num)
  exact zero_lt_one.trans_le (Chain.contact_two_lower_bound _ hZero hOne)

/-- Certified density bracket for n-butane with the PV segment count,
    T*=2 (475.4 K) and p*=0.37, using the raw LeanSAFT model. -/
theorem density_root :
    ∃ r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214, pressure 2 2.134 r = 0.37 :=
  exists_density_in_bracket 2 2.134 0.37 _ _ (by norm_num)
    (fun _ hr => contact_positive hr) lower_pressure_lt_target.le target_lt_upper_pressure.le

/-- Evaluate the derivative of the same density series used in the pressure. -/
private noncomputable def seriesSlope (s : ℝ) (step : Nat) : List ℝ → Nat → ℝ
  | [], _ => 0
  | a :: rest, power =>
    a * (power : ℝ) * s ^ (power - 1) + seriesSlope s step rest (power + step)

private theorem densitySeries_hasDerivAt (s : ℝ) (step : Nat) (a : List ℝ) (power : Nat) :
    HasDerivAt (fun x => JZG.densitySeries x step a power)
      (seriesSlope s step a power) s := by
  induction a generalizing power with
  | nil =>
    simpa [JZG.densitySeries, seriesSlope] using hasDerivAt_const s (0 : ℝ)
  | cons head tail ih =>
    simpa only [JZG.densitySeries, seriesSlope, mul_assoc] using
      ((hasDerivAt_pow power s).const_mul head).fun_add (ih (power + step))

private noncomputable def aSlope (s : ℝ) : ℝ :=
  seriesSlope s 1 (JZG.polynomialCoefficients Real.sqrt 2) 2

private noncomputable def bSeries (s : ℝ) : ℝ :=
  JZG.densitySeries s 2 (JZG.dampedCoefficients 2) 3

private noncomputable def bSlope (s : ℝ) : ℝ :=
  seriesSlope s 2 (JZG.dampedCoefficients 2) 3

private noncomputable def referenceSlope (s : ℝ) : ℝ :=
  aSlope s + JZG.damping Real.exp s * (bSlope s - 6 * s * bSeries s)

private theorem referencePressure_hasDerivAt (s : ℝ) :
    HasDerivAt (JZG.residualPressure 2) (referenceSlope s) s := by
  have hExp : HasDerivAt (fun x : ℝ => -(3 * x ^ 2)) (-6 * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).fun_neg using 1
    simp only [Nat.cast_ofNat, show (2 : Nat) - 1 = 1 by decide, pow_one]
    ring
  have hDamping : HasDerivAt (JZG.damping Real.exp) (JZG.damping Real.exp s * (-6 * s)) s :=
    hExp.exp
  have hA := densitySeries_hasDerivAt s 1 (JZG.polynomialCoefficients Real.sqrt 2) 2
  have hB := densitySeries_hasDerivAt s 2 (JZG.dampedCoefficients 2) 3
  convert hA.fun_add (hDamping.fun_mul hB) using 1
  · rfl
  · unfold referenceSlope aSlope bSlope bSeries
    ring

private theorem pressure_hasDerivAt {r : ℝ} (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    HasDerivAt (pressure 2 2.134)
      (2 + referenceSlope (2.134 * r) * 2.134 + Chain.pressureSlope 2 2.134 r) r :=
  ((hasDerivAt_mul_const (x := r) (2 : ℝ)).fun_add
    ((referencePressure_hasDerivAt (2.134 * r)).comp r (hasDerivAt_const_mul (2.134 : ℝ)))).fun_add
    (Chain.pressureContribution_hasDerivAt 2 2.134 r (contact_positive hr))

private theorem segment_bounds {r : ℝ} (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    2.134 * r ∈ Set.Icc (0.53467822408 : ℝ) 0.53467826676 := by
  constructor <;> linarith only [hr.1, hr.2]

private theorem power_bounds {s : ℝ} (hs : s ∈ Set.Icc (0.53467822408 : ℝ) 0.53467826676)
    (n : Nat) : (0.53467822408 : ℝ) ^ n ≤ s ^ n ∧ s ^ n ≤ (0.53467826676 : ℝ) ^ n :=
  ⟨pow_le_pow_left₀ (by norm_num) hs.1 n,
    pow_le_pow_left₀ (le_trans (by norm_num) hs.1) hs.2 n⟩

private theorem referenceSeries_bounds {s : ℝ}
    (hs : s ∈ Set.Icc (0.53467822408 : ℝ) 0.53467826676) :
    539.7182 ≤ aSlope s ∧ bSeries s ≤ -237.9877 ∧ -2026.153 ≤ bSlope s := by
  have hsqrt : (1.414213562373095 : ℝ) * 0.53467822408 ≤ Real.sqrt 2 * s :=
    mul_le_mul sqrt_two_bounds.1 hs.1 (by norm_num) (Real.sqrt_nonneg _)
  have h := power_bounds hs
  refine ⟨?_, ?_, ?_⟩
  · norm_num [aSlope, seriesSlope, JZG.polynomialCoefficients]
    linarith only [hs.1, hs.2, hsqrt, (h 2).1, (h 3).2, (h 4).1, (h 5).2,
      (h 6).2, (h 7).1, (h 8).1]
  · norm_num [bSeries, JZG.densitySeries, JZG.dampedCoefficients]
    linarith only [(h 3).1, (h 5).1, (h 7).1, (h 9).1, (h 11).1, (h 13).1]
  · norm_num [bSlope, seriesSlope, JZG.dampedCoefficients]
    linarith only [(h 2).2, (h 4).2, (h 6).2, (h 8).2, (h 10).2, (h 12).2]

private theorem contact_bounds {s : ℝ}
    (hs : s ∈ Set.Icc (0.53467822408 : ℝ) 0.53467826676) :
    (1.32190 ≤ Chain.contact 2 s ∧ Chain.contact 2 s ≤ 1.32191) ∧
    (1.43664 ≤ Chain.contactSlope 2 s ∧ Chain.contactSlope 2 s ≤ 1.43665) ∧
    Chain.contactCurvature 2 s ≤ 5.22027 := by
  have h := power_bounds hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · norm_num [Chain.contact, Chain.contactFromCoefficients, Chain.contactCoefficients, JZG.densitySeries]
    linarith only [hs.1, (h 2).1, (h 3).2, (h 4).1, (h 5).2]
  · norm_num [Chain.contact, Chain.contactFromCoefficients, Chain.contactCoefficients, JZG.densitySeries]
    linarith only [hs.2, (h 2).2, (h 3).1, (h 4).2, (h 5).1]
  · norm_num [Chain.contactSlope, Chain.contactDerivative, Chain.differentiatedCoefficients,
      Chain.contactCoefficients, JZG.densitySeries]
    linarith only [hs.1, (h 2).2, (h 3).1, (h 4).2]
  · norm_num [Chain.contactSlope, Chain.contactDerivative, Chain.differentiatedCoefficients,
      Chain.contactCoefficients, JZG.densitySeries]
    linarith only [hs.2, (h 2).1, (h 3).2, (h 4).1]
  · norm_num [Chain.contactCurvature, Chain.differentiatedCoefficients,
      Chain.contactCoefficients, JZG.densitySeries]
    linarith only [hs.1, (h 2).2, (h 3).1]

private theorem referenceSlope_bound {s : ℝ}
    (hs : s ∈ Set.Icc (0.53467822408 : ℝ) 0.53467826676) :
    10.838 ≤ 2 + referenceSlope s * 2.134 := by
  rcases referenceSeries_bounds hs with ⟨hA, hB, hB'⟩
  have hS : 0 ≤ s := le_trans (by norm_num) hs.1
  have hDamp : JZG.damping Real.exp s ≤ 0.424161 := by
    unfold JZG.damping
    calc
      Real.exp (-(3 * s ^ 2)) ≤ Real.exp (-(3 * (2.134 * 0.25055212) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        linarith only [(power_bounds hs 2).1]
      _ ≤ 0.424161 := exp_at_lower_bounds.2.trans (by norm_num)
  have hProduct : 6 * s * 237.9877 ≤ 6 * s * (-bSeries s) :=
    mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
  have hInner : -1262.672 ≤ bSlope s - 6 * s * bSeries s := by
    linarith only [hB', hProduct, hs.1]
  have hDamped : -1262.672 * (0.424161 : ℝ) ≤
      JZG.damping Real.exp s * (bSlope s - 6 * s * bSeries s) := by
    calc
      _ ≤ -1262.672 * JZG.damping Real.exp s :=
        mul_le_mul_of_nonpos_left hDamp (by norm_num)
      _ ≤ (bSlope s - 6 * s * bSeries s) * JZG.damping Real.exp s :=
        mul_le_mul_of_nonneg_right hInner (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  unfold referenceSlope
  linarith only [hA, hDamped]

private theorem chainSlope_bound {r : ℝ} (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    -4.431 ≤ Chain.pressureSlope 2 2.134 r := by
  let s := (2.134 : ℝ) * r
  let g := Chain.contact 2 s
  let g₁ := Chain.contactSlope 2 s
  let g₂ := Chain.contactCurvature 2 s
  obtain ⟨⟨hgLow, hgHigh⟩, ⟨hg₁Low, hg₁High⟩, hg₂High⟩ := contact_bounds (segment_bounds hr)
  have hgPos : 0 < g := contact_positive hr
  have hg₁Nonneg : 0 ≤ g₁ := le_trans (by norm_num) hg₁Low
  have hrNonneg : 0 ≤ r := le_trans (by norm_num) hr.1
  have hRatio : g₁ / g ≤ (1.43665 : ℝ) / 1.32190 :=
    div_le_div₀ (by norm_num) hg₁High (by norm_num) hgLow
  have hNumerator : g₂ * g - g₁ ^ 2 ≤
      (5.22027 : ℝ) * 1.32191 - 1.43664 ^ 2 :=
    sub_le_sub (mul_le_mul hg₂High hgHigh hgPos.le (by norm_num))
      (pow_le_pow_left₀ (by norm_num) hg₁Low 2)
  have hQuotient : (g₂ * g - g₁ ^ 2) / g ^ 2 ≤
      ((5.22027 : ℝ) * 1.32191 - 1.43664 ^ 2) / 1.32190 ^ 2 :=
    div_le_div₀ (by norm_num) hNumerator (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hgLow 2)
  have hFirst : 2 * r * (g₁ / g) ≤ 2 * 0.25055214 * ((1.43665 : ℝ) / 1.32190) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) hRatio
      (div_nonneg hg₁Nonneg hgPos.le) (by norm_num)
  have hSecond : r ^ 2 * 2.134 * ((g₂ * g - g₁ ^ 2) / g ^ 2) ≤
      0.25055214 ^ 2 * 2.134 * (((5.22027 : ℝ) * 1.32191 - 1.43664 ^ 2) / 1.32190 ^ 2) := by
    calc
      _ ≤ r ^ 2 * 2.134 * (((5.22027 : ℝ) * 1.32191 - 1.43664 ^ 2) / 1.32190 ^ 2) :=
        mul_le_mul_of_nonneg_left hQuotient (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrNonneg hr.2 2) (by norm_num))
        (by norm_num)
  have hScaled := mul_le_mul_of_nonpos_left (add_le_add hFirst hSecond)
    (show 2 * (1 - (2.134 : ℝ)) * 2.134 ≤ 0 by norm_num)
  change -4.431 ≤ 2 * (1 - (2.134 : ℝ)) * 2.134 *
    (2 * r * (g₁ / g) + r ^ 2 * 2.134 * ((g₂ * g - g₁ ^ 2) / g ^ 2))
  exact (by norm_num : (-4.431 : ℝ) ≤ _).trans hScaled

/-- Uniform lower bound on the reduced pressure slope over the entire bracket. -/
theorem pressure_slope_lower_bound {r : ℝ}
    (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    6.4 ≤ deriv (pressure 2 2.134) r := by
  rw [(pressure_hasDerivAt hr).deriv]
  linarith only [referenceSlope_bound (segment_bounds hr), chainSlope_bound hr]

private theorem pressure_growth {x y : ℝ}
    (hx : x ∈ Set.Icc (0.25055212 : ℝ) 0.25055214)
    (hy : y ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) (hxy : x ≤ y) :
    6.4 * (y - x) ≤ pressure 2 2.134 y - pressure 2 2.134 x := by
  have hDiff : ∀ r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214,
      DifferentiableAt ℝ (pressure 2 2.134) r :=
    fun _ hr => (pressure_hasDerivAt hr).differentiableAt
  exact (convex_Icc (𝕜 := ℝ) (0.25055212 : ℝ) 0.25055214).mul_sub_le_image_sub_of_le_deriv
    (fun _ hr => (hDiff _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => (hDiff _ (interior_subset hr)).differentiableWithinAt)
    (fun _ hr => pressure_slope_lower_bound (interior_subset hr)) x hx y hy hxy

private theorem pressure_distance {x y : ℝ}
    (hx : x ∈ Set.Icc (0.25055212 : ℝ) 0.25055214)
    (hy : y ∈ Set.Icc (0.25055212 : ℝ) 0.25055214) :
    6.4 * |x - y| ≤ |pressure 2 2.134 x - pressure 2 2.134 y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pressure_growth hx hy h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pressure_growth hy hx h).trans (le_abs_self _)

theorem density_unique :
    ∃! r, r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214 ∧ pressure 2 2.134 r = 0.37 := by
  obtain ⟨r, hr, hRoot⟩ := density_root
  refine ⟨r, ⟨hr, hRoot⟩, ?_⟩
  intro x hx
  have h := pressure_distance hx.1 hr
  rw [hx.2, hRoot, sub_self, abs_zero] at h
  have hZero : |x - r| = 0 := le_antisymm (by linarith only [h]) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hZero)

set_option maxHeartbeats 3000000 in
private theorem estimate_exp_bounds :
    0.424160871834765730 ≤ Real.exp (-(3 * (2.134 * 0.250552130384) ^ 2)) ∧
      Real.exp (-(3 * (2.134 * 0.250552130384) ^ 2)) ≤ 0.424160871834765752 := by
  have h := abs_le.mp (Real.exp_bound (x := -(3 * ((2.134 : ℝ) * 0.250552130384) ^ 2))
    (n := 18) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxHeartbeats 2000000 in
theorem estimate_pressure_residual :
    |pressure 2 2.134 0.250552130384 - 0.37| ≤ 0.000000000005 := by
  have hExp := estimate_exp_bounds
  norm_num at hExp
  apply abs_le.mpr
  constructor <;> norm_num [pressure, pressureFromParts, JZG.residualPressure,
    JZG.residualPressureFromCoefficients, JZG.damping, JZG.polynomialCoefficients,
    JZG.dampedCoefficients, JZG.densitySeries, Chain.pressureContribution,
    Chain.compressibilityContribution, Chain.contact, Chain.contactSlope,
    Chain.contactFromCoefficients, Chain.contactCoefficients, Chain.contactDerivative,
    Chain.differentiatedCoefficients] <;>
    linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2, hExp.1, hExp.2]

/-- Error in the exact decimal estimate, obtained from the pressure residual
    and the uniform slope bound, for the root in the specified bracket. -/
theorem density_error_bound {r : ℝ} (hr : r ∈ Set.Icc (0.25055212 : ℝ) 0.25055214)
    (hRoot : pressure 2 2.134 r = 0.37) : |r - 0.250552130384| ≤ 0.0000000000008 := by
  have h := pressure_distance hr (show (0.250552130384 : ℝ) ∈ Set.Icc 0.25055212 0.25055214 by
    constructor <;> norm_num)
  rw [hRoot, abs_sub_comm (0.37 : ℝ)] at h
  linarith only [h.trans estimate_pressure_residual]

end NButane
end LeanSAFT.SoftSAFT
