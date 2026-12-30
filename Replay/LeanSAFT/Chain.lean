module

public import LeanSAFT.ChainEvaluation
public import LeanSAFT.Helmholtz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Topology

namespace LeanSAFT.Chain

noncomputable def contact (temperature segmentDensity : ℝ) : ℝ :=
  contactFromCoefficients (contactCoefficients (1 / temperature)) segmentDensity

noncomputable def contactSlope (temperature segmentDensity : ℝ) : ℝ :=
  contactDerivative Nat.cast (contactCoefficients (1 / temperature)) segmentDensity

private theorem densitySeries_hasDerivAt (a : List ℝ) (s : ℝ) (n : Nat) :
    HasDerivAt (fun r => JZG.densitySeries r 1 a (n + 1))
      (JZG.densitySeries s 1 (differentiatedCoefficients Nat.cast a n) n) s := by
  induction a generalizing n with
  | nil =>
    simpa [JZG.densitySeries, differentiatedCoefficients] using hasDerivAt_const s (0 : ℝ)
  | cons head tail ih =>
    simp only [JZG.densitySeries, differentiatedCoefficients]
    have hTerm := (hasDerivAt_pow (n + 1) s).const_mul head
    convert hTerm.fun_add (ih (n + 1)) using 1
    simp only [Nat.add_sub_cancel, mul_assoc]

theorem contact_hasDerivAt (temperature s : ℝ) :
    HasDerivAt (contact temperature) (contactSlope temperature s) s :=
  (densitySeries_hasDerivAt (contactCoefficients (1 / temperature)) s 0).const_add 1

noncomputable def contactCurvature (temperature s : ℝ) : ℝ :=
  let first := differentiatedCoefficients Nat.cast (contactCoefficients (1 / temperature)) 0
  JZG.densitySeries s 1 (differentiatedCoefficients Nat.cast first.tail 0) 0

private theorem densitySeriesFromZero_hasDerivAt (a : List ℝ) (s : ℝ) :
    HasDerivAt (fun r => JZG.densitySeries r 1 a 0)
      (JZG.densitySeries s 1 (differentiatedCoefficients Nat.cast a.tail 0) 0) s := by
  cases a with
  | nil => simpa [JZG.densitySeries, differentiatedCoefficients] using hasDerivAt_const s (0 : ℝ)
  | cons head tail =>
    simpa [JZG.densitySeries] using (densitySeries_hasDerivAt tail s 0).const_add head

theorem contactSlope_hasDerivAt (temperature s : ℝ) :
    HasDerivAt (contactSlope temperature) (contactCurvature temperature s) s :=
  densitySeriesFromZero_hasDerivAt
    (differentiatedCoefficients Nat.cast (contactCoefficients (1 / temperature)) 0) s

theorem contact_zero_density (temperature : ℝ) : contact temperature 0 = 1 := by
  simp [contact, contactFromCoefficients, contactCoefficients, JZG.densitySeries]

/-- Each fixed positive temperature has a neighborhood of the dilute limit
    on which the raw contact value is in the physical logarithm domain. -/
theorem contact_positive_near_zero (temperature : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 < contact temperature s := by
  have h : 0 < contact temperature 0 := by simp [contact_zero_density]
  exact (contact_hasDerivAt temperature 0).continuousAt.eventually (eventually_gt_nhds h)

/-- Exact Bernstein-form identity for a single isotherm. The numbers include
    the binomial factors and describe the polynomial `contact 2 s - 1`. -/
private theorem contact_two_bernstein (s : ℝ) :
    contact 2 s = 1 + (0.0448030959961325 * s * (1 - s) ^ 4
      + 1.6492863786307725 * s ^ 2 * (1 - s) ^ 3
      + 1.3302953622205225 * s ^ 3 * (1 - s) ^ 2
      + 4.1138039027931325 * s ^ 4 * (1 - s)
      + 1.66598480365763125 * s ^ 5) := by
  norm_num [contact, contactFromCoefficients, contactCoefficients, JZG.densitySeries]
  ring

/-- Certified contact lower bound for the raw fit at T*=2 and 0 ≤ s ≤ 1. -/
theorem contact_two_lower_bound (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    1 ≤ contact 2 s := by
  have hComplement : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  rw [contact_two_bernstein]
  apply le_add_of_nonneg_right
  positivity

/-- The raw fit can leave the physical log domain when extrapolated. -/
theorem raw_contact_negative_at_two : contact 2 2 < 0 := by
  rw [contact_two_bernstein]
  norm_num

/-- Molecular reduced density `r` uses the chain count. The fit uses `m*r`. -/
noncomputable def alpha (temperature segments molecularDensity : ℝ) : ℝ :=
  alphaFromContact Real.log segments (contact temperature (segments * molecularDensity))

/-- The Julia legacy convention multiplies the contact value by exp(-1/T*). -/
noncomputable def legacyAlpha (temperature segments molecularDensity : ℝ) : ℝ :=
  alphaFromContact Real.log segments
    (contact temperature (segments * molecularDensity) * Real.exp (-(1 / temperature)))

theorem legacyAlpha_shift (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    legacyAlpha temperature segments r = alpha temperature segments r + (segments - 1) / temperature := by
  unfold legacyAlpha alpha alphaFromContact
  rw [Real.log_mul hg.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Explicit chain Helmholtz slope with respect to molecular reduced density. -/
noncomputable def alphaSlope (temperature segments r : ℝ) : ℝ :=
  (1 - segments) * segments * contactSlope temperature (segments * r) /
    contact temperature (segments * r)

theorem alpha_hasDerivAt (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    HasDerivAt (alpha temperature segments) (alphaSlope temperature segments r) r := by
  have hContact := (contact_hasDerivAt temperature (segments * r)).comp r
    (hasDerivAt_const_mul segments)
  have hLog := (Real.hasDerivAt_log hg.ne').comp r hContact
  convert hLog.const_mul (1 - segments) using 1
  · rfl
  · unfold alphaSlope
    ring

theorem legacyAlpha_hasDerivAt (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    HasDerivAt (legacyAlpha temperature segments) (alphaSlope temperature segments r) r := by
  have hContact := (contact_hasDerivAt temperature (segments * r)).comp r
    (hasDerivAt_const_mul segments)
  have hPositive : ∀ᶠ x in 𝓝 r, 0 < contact temperature (segments * x) :=
    hContact.continuousAt.eventually (eventually_gt_nhds hg)
  refine ((alpha_hasDerivAt temperature segments r hg).add_const
    ((segments - 1) / temperature)).congr_of_eventuallyEq ?_
  filter_upwards [hPositive] with x hx
  exact legacyAlpha_shift temperature segments x hx

theorem alpha_at_monomer (temperature r : ℝ) : alpha temperature 1 r = 0 := by
  simp [alpha, alphaFromContact]

theorem alpha_at_zero_density (temperature segments : ℝ) :
    alpha temperature segments 0 = 0 := by
  simp [alpha, alphaFromContact, contact_zero_density]

/-- The executable Z contribution equals r ∂α_chain/∂r at fixed T and m. -/
theorem compressibility_fromHelmholtz (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    compressibilityContribution segments (segments * r) (contact temperature (segments * r))
      (contactSlope temperature (segments * r)) =
        r * deriv (alpha temperature segments) r := by
  rw [(alpha_hasDerivAt temperature segments r hg).deriv]
  unfold compressibilityContribution alphaSlope
  ring

/-- Chain pressure contribution in units of epsilon / sigma³. -/
noncomputable def pressureContribution (temperature segments r : ℝ) : ℝ :=
  r * temperature * compressibilityContribution segments (segments * r)
    (contact temperature (segments * r)) (contactSlope temperature (segments * r))

theorem pressure_at_monomer (temperature r : ℝ) : pressureContribution temperature 1 r = 0 := by
  simp [pressureContribution, compressibilityContribution]

theorem pressure_fromHelmholtz (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    pressureContribution temperature segments r =
        temperature * r ^ 2 * deriv (alpha temperature segments) r := by
  unfold pressureContribution
  rw [compressibility_fromHelmholtz temperature segments r hg]
  ring

/-- Fixed-temperature density derivative of the chain pressure contribution. -/
noncomputable def pressureSlope (temperature segments r : ℝ) : ℝ :=
  let s := segments * r
  let g := contact temperature s
  let g₁ := contactSlope temperature s
  let g₂ := contactCurvature temperature s
  temperature * (1 - segments) * segments *
    (2 * r * (g₁ / g) + r ^ 2 * segments * ((g₂ * g - g₁ ^ 2) / g ^ 2))

theorem pressureContribution_hasDerivAt (temperature segments r : ℝ)
    (hg : 0 < contact temperature (segments * r)) :
    HasDerivAt (pressureContribution temperature segments) (pressureSlope temperature segments r) r := by
  have hScale := hasDerivAt_const_mul (x := r) segments
  have hContact := (contact_hasDerivAt temperature (segments * r)).comp r hScale
  have hSlope := (contactSlope_hasDerivAt temperature (segments * r)).comp r hScale
  have hQuotient := hSlope.fun_div hContact hg.ne'
  have hProduct := ((hasDerivAt_pow 2 r).fun_mul hQuotient).const_mul
    (temperature * (1 - segments) * segments)
  convert hProduct using 1
  · funext x
    unfold pressureContribution compressibilityContribution
    change x * temperature * ((1 - segments) * (segments * x) *
      contactSlope temperature (segments * x) / contact temperature (segments * x)) =
      (temperature * (1 - segments) * segments) *
      (x ^ 2 * (contactSlope temperature (segments * x) / contact temperature (segments * x)))
    ring
  · simp only [pressureSlope, Function.comp_apply, Nat.cast_ofNat,
      show (2 : Nat) - 1 = 1 by decide, pow_one]
    ring

end LeanSAFT.Chain
