module

public import LeanSAFT.BracketChecker
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.SoftSAFT

private theorem seriesSlope_hasDerivAt (s : ℝ) (step : ℕ) (a : List ℝ) (power : ℕ) :
    HasDerivAt (fun x => seriesSlope x step a power) (seriesCurvature s step a power) s := by
  induction a generalizing power with
  | nil =>
    simpa [seriesSlope, seriesCurvature] using hasDerivAt_const s (0 : ℝ)
  | cons head tail ih =>
    simpa only [seriesSlope, seriesCurvature, mul_assoc] using
      ((hasDerivAt_pow (power - 1) s).const_mul (head * (power : ℝ))).fun_add (ih (power + step))

@[expose] noncomputable def referenceCurvature (t s damp : ℝ) : ℝ :=
  seriesCurvature s 1 (JZG.polynomialCoefficients Real.sqrt t) 2 +
    damp * (seriesCurvature s 2 (JZG.dampedCoefficients t) 3 -
      12 * s * seriesSlope s 2 (JZG.dampedCoefficients t) 3 +
      (36 * s ^ 2 - 6) * JZG.densitySeries s 2 (JZG.dampedCoefficients t) 3)

private theorem referenceSlope_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun x => referenceSlope t x (JZG.damping Real.exp x))
      (referenceCurvature t s (JZG.damping Real.exp s)) s := by
  have hA := seriesSlope_hasDerivAt s 1 (JZG.polynomialCoefficients Real.sqrt t) 2
  have hB := densitySeries_hasDerivAt s 2 (JZG.dampedCoefficients t) 3
  have hB' := seriesSlope_hasDerivAt s 2 (JZG.dampedCoefficients t) 3
  have hLinear := (hasDerivAt_id s).const_mul (6 : ℝ)
  convert hA.fun_add ((damping_hasDerivAt s).fun_mul (hB'.fun_sub (hLinear.fun_mul hB))) using 1
  · rfl
  · unfold referenceCurvature
    simp only [id_eq]
    ring

@[expose] noncomputable def contactThird (t s : ℝ) : ℝ :=
  seriesSlope s 1 (Chain.differentiatedCoefficients Nat.cast
    (Chain.differentiatedCoefficients Nat.cast (Chain.contactCoefficients (1 / t)) 0).tail 0) 0

private theorem contactCurvature_hasDerivAt (t s : ℝ) :
    HasDerivAt (Chain.contactCurvature t) (contactThird t s) s := by
  simpa only [← BracketChecker.contactCurvature_eq_polynomial, contactThird] using
    (densitySeries_hasDerivAt s 1 (Chain.differentiatedCoefficients Nat.cast
      (Chain.differentiatedCoefficients Nat.cast (Chain.contactCoefficients (1 / t)) 0).tail 0) 0)

/-- The cleared molecular pressure slope, expressed in reduced segment density. -/
@[expose] noncomputable def segmentSlope (t m s : ℝ) : ℝ :=
  let g := Chain.contact t s
  let g₁ := Chain.contactSlope t s
  let g₂ := Chain.contactCurvature t s
  (t + referenceSlope t s (JZG.damping Real.exp s) * m) * g ^ 2 +
    t * (1 - m) * (2 * s * g₁ * g + s ^ 2 * (g₂ * g - g₁ ^ 2))

theorem segmentSlope_eq (t m r : ℝ) : segmentSlope t m (m * r) = bracketSlope t m r := by
  unfold segmentSlope bracketSlope bracketSlopeWithDamping
  ring

/-- Segment-density derivative of the cleared slope, with damping supplied for interval checks. -/
@[expose] noncomputable def segmentSlopeRate (t m s damp : ℝ) : ℝ :=
  let g := Chain.contact t s
  let g₁ := Chain.contactSlope t s
  let g₂ := Chain.contactCurvature t s
  let g₃ := contactThird t s
  referenceCurvature t s damp * m * g ^ 2 +
    (t + referenceSlope t s damp * m) * (2 * g * g₁) +
    t * (1 - m) * (2 * g₁ * g + 4 * s * g₂ * g + s ^ 2 * (g₃ * g - g₁ * g₂))

theorem segmentSlope_hasDerivAt (t m s : ℝ) :
    HasDerivAt (segmentSlope t m) (segmentSlopeRate t m s (JZG.damping Real.exp s)) s := by
  have hg := Chain.contact_hasDerivAt t s
  have hg₁ := Chain.contactSlope_hasDerivAt t s
  have hg₂ := contactCurvature_hasDerivAt t s
  have hRef := ((referenceSlope_hasDerivAt t s).mul_const m).const_add t
  have hLinear := (hasDerivAt_id s).const_mul (2 : ℝ)
  have hQuadratic := hasDerivAt_pow 2 s
  have hChain := (((hLinear.fun_mul hg₁).fun_mul hg).fun_add
    (hQuadratic.fun_mul ((hg₂.fun_mul hg).fun_sub (hg₁.pow 2)))).const_mul (t * (1 - m))
  convert (hRef.fun_mul (hg.pow 2)).fun_add hChain using 1
  · rfl
  · unfold segmentSlopeRate
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    ring

theorem segmentSlopeRate_neg_of_damping {t m s lower upper : ℝ}
    (hDamping : Real.exp (-(3 * s ^ 2)) ∈ Set.Icc lower upper)
    (hRate : ∀ damp ∈ Set.Icc lower upper, segmentSlopeRate t m s damp < 0) :
    segmentSlopeRate t m s (JZG.damping Real.exp s) < 0 :=
  hRate _ hDamping

/-- A decreasing cleared slope gives at most one stationary point on a positive-contact bracket. -/
theorem turning_point_on_contact {t m lo hi c : ℝ}
    (hm : 0 < m) (hContact : ∀ r ∈ Set.Icc lo hi, 0 < Chain.contact t (m * r))
    (hRate : ∀ s ∈ Set.Icc (m * lo) (m * hi),
      segmentSlopeRate t m s (JZG.damping Real.exp s) < 0)
    (hc : c ∈ Set.Icc lo hi) (hZero : deriv (pressure t m) c = 0) :
    (∀ x ∈ Set.Icc lo hi, deriv (pressure t m) x = 0 → x = c) ∧
      StrictMonoOn (pressure t m) (Set.Icc lo c) ∧
      StrictAntiOn (pressure t m) (Set.Icc c hi) := by
  have hSegment (r : ℝ) (hr : r ∈ Set.Icc lo hi) : m * r ∈ Set.Icc (m * lo) (m * hi) :=
    ⟨mul_le_mul_of_nonneg_left hr.1 hm.le,
      mul_le_mul_of_nonneg_left hr.2 hm.le⟩
  have hSlope : StrictAntiOn (segmentSlope t m) (Set.Icc (m * lo) (m * hi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s _ => (segmentSlope_hasDerivAt t m s).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [(segmentSlope_hasDerivAt t m s).deriv]
        exact hRate s (interior_subset hs))
  have hSegmentZero (x : ℝ) (hx : x ∈ Set.Icc lo hi)
      (hz : deriv (pressure t m) x = 0) : segmentSlope t m (m * x) = 0 := by
    rw [segmentSlope_eq, bracketSlope_eq _ _ _ (hContact x hx),
      ← (pressure_hasDerivAt t m x (hContact x hx)).deriv, hz, zero_mul]
  have hZero' := hSegmentZero c hc hZero
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hz
    have hEq := hSlope.injOn (hSegment x hx) (hSegment c hc)
      ((hSegmentZero x hx hz).trans hZero'.symm)
    exact mul_left_cancel₀ hm.ne' hEq
  · have hSub : Set.Icc lo c ⊆ Set.Icc lo hi := fun _ hx => ⟨hx.1, hx.2.trans hc.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc lo c)
      (fun x hx => (pressure_hasDerivAt t m x (hContact x (hSub hx))).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Icc lo hi := hSub (interior_subset hx)
    rw [interior_Icc] at hx
    have hlt := hSlope (hSegment x hx') (hSegment c hc) (mul_lt_mul_of_pos_left hx.2 hm)
    rw [hZero', segmentSlope_eq] at hlt
    exact (bracketSlope_pos_iff (hContact x hx')).mp hlt
  · have hSub : Set.Icc c hi ⊆ Set.Icc lo hi := fun _ hx => ⟨hc.1.trans hx.1, hx.2⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc c hi)
      (fun x hx => (pressure_hasDerivAt t m x (hContact x (hSub hx))).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Icc lo hi := hSub (interior_subset hx)
    rw [interior_Icc] at hx
    have hlt := hSlope (hSegment c hc) (hSegment x hx') (mul_lt_mul_of_pos_left hx.1 hm)
    rw [hZero', segmentSlope_eq] at hlt
    exact (bracketSlope_neg_iff (hContact x hx')).mp hlt

theorem BracketCertificate.turning_point {t m target lo hi c : ℝ}
    (h : BracketCertificate t m target lo hi)
    (hRate : ∀ s ∈ Set.Icc (m * lo) (m * hi),
      segmentSlopeRate t m s (JZG.damping Real.exp s) < 0)
    (hc : c ∈ Set.Icc lo hi) (hZero : deriv (pressure t m) c = 0) :
    (∀ x ∈ Set.Icc lo hi, deriv (pressure t m) x = 0 → x = c) ∧
      StrictMonoOn (pressure t m) (Set.Icc lo c) ∧
      StrictAntiOn (pressure t m) (Set.Icc c hi) :=
  turning_point_on_contact h.segments_pos h.contact hRate hc hZero

namespace BracketChecker

/-- Normalize the derivative of the cleared slope and verify its sign on a segment interval. -/
macro "check_segment_slope_rate" : tactic =>
  `(tactic| (
    norm_num [segmentSlopeRate, referenceCurvature, contactThird, seriesCurvature,
      JZG.polynomialCoefficients, JZG.dampedCoefficients]
    check_eos_interval))

end BracketChecker
end LeanSAFT.SoftSAFT
