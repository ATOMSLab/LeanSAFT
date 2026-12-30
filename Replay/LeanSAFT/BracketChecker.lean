module

public import LeanSAFT.DensityInversion
import all LeanSAFT.SoftSAFT
import all LeanSAFT.LennardJones
import all LeanSAFT.Chain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public meta import Mathlib.Tactic.Inclusion.ExtensionAPI.Attr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.SoftSAFT

@[expose] noncomputable def seriesSlope (s : ℝ) (step : Nat) : List ℝ → Nat → ℝ
  | [], _ => 0
  | a :: rest, power =>
    a * (power : ℝ) * s ^ (power - 1) + seriesSlope s step rest (power + step)


@[expose] noncomputable def seriesCurvature (s : ℝ) (step : ℕ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | a :: rest, power =>
    a * (power : ℝ) * ((power - 1 : ℕ) : ℝ) * s ^ (power - 1 - 1) +
      seriesCurvature s step rest (power + step)


theorem densitySeries_hasDerivAt (s : ℝ) (step : Nat) (a : List ℝ) (power : Nat) :
    HasDerivAt (fun x => JZG.densitySeries x step a power)
      (seriesSlope s step a power) s := by
  induction a generalizing power with
  | nil =>
    simpa [JZG.densitySeries, seriesSlope] using hasDerivAt_const s (0 : ℝ)
  | cons head tail ih =>
    simpa only [JZG.densitySeries, seriesSlope, mul_assoc] using
      ((hasDerivAt_pow power s).const_mul head).fun_add (ih (power + step))

@[expose] noncomputable def referenceSlope (t s damp : ℝ) : ℝ :=
  seriesSlope s 1 (JZG.polynomialCoefficients Real.sqrt t) 2 +
    damp * (seriesSlope s 2 (JZG.dampedCoefficients t) 3 -
      6 * s * JZG.densitySeries s 2 (JZG.dampedCoefficients t) 3)

theorem damping_hasDerivAt (s : ℝ) :
    HasDerivAt (JZG.damping Real.exp) (JZG.damping Real.exp s * (-6 * s)) s := by
  have hExp : HasDerivAt (fun x : ℝ => -(3 * x ^ 2)) (-6 * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).fun_neg using 1
    simp only [Nat.cast_ofNat, show (2 : Nat) - 1 = 1 by decide, pow_one]
    ring
  exact hExp.exp

private theorem referencePressure_hasDerivAt (t s : ℝ) :
    HasDerivAt (JZG.residualPressure t) (referenceSlope t s (JZG.damping Real.exp s)) s := by
  have hA := densitySeries_hasDerivAt s 1 (JZG.polynomialCoefficients Real.sqrt t) 2
  have hB := densitySeries_hasDerivAt s 2 (JZG.dampedCoefficients t) 3
  convert hA.fun_add ((damping_hasDerivAt s).fun_mul hB) using 1
  · rfl
  · unfold referenceSlope
    ring

/-- Fixed-temperature slope with respect to reduced molecular density. -/
noncomputable def pressureSlope (t m r : ℝ) : ℝ :=
  t + referenceSlope t (m * r) (JZG.damping Real.exp (m * r)) * m + Chain.pressureSlope t m r

theorem pressure_hasDerivAt (t m r : ℝ) (hg : 0 < Chain.contact t (m * r)) :
    HasDerivAt (pressure t m) (pressureSlope t m r) r :=
  ((hasDerivAt_mul_const (x := r) t).fun_add
    ((referencePressure_hasDerivAt t (m * r)).comp r (hasDerivAt_const_mul m))).fun_add
    (Chain.pressureContribution_hasDerivAt t m r hg)

/-- Pressure residual with the contact denominator cleared. -/
@[expose] noncomputable def bracketResidual (t m target r : ℝ) : ℝ :=
  let s := m * r
  (r * t + JZG.residualPressure t s - target) * Chain.contact t s +
    r * t * (1 - m) * s * Chain.contactSlope t s

theorem bracketResidual_eq (t m target r : ℝ) (hg : 0 < Chain.contact t (m * r)) :
    bracketResidual t m target r = (pressure t m r - target) * Chain.contact t (m * r) := by
  unfold bracketResidual pressure pressureFromParts Chain.pressureContribution
    Chain.compressibilityContribution
  dsimp only
  generalize Chain.contact t (m * r) = g at hg ⊢
  field_simp [hg.ne']
  ring

/-- Cleared slope written as a function of the damping factor for interval checking. -/
@[expose] noncomputable def bracketSlopeWithDamping (t m r damp : ℝ) : ℝ :=
  let s := m * r
  let g := Chain.contact t s
  let g₁ := Chain.contactSlope t s
  let g₂ := Chain.contactCurvature t s
  (t + referenceSlope t s damp * m) * g ^ 2 +
    t * (1 - m) * m * (2 * r * g₁ * g + r ^ 2 * m * (g₂ * g - g₁ ^ 2))

/-- Pressure slope multiplied by the square of the contact value. -/
@[expose] noncomputable def bracketSlope (t m r : ℝ) : ℝ :=
  bracketSlopeWithDamping t m r (JZG.damping Real.exp (m * r))

theorem bracketSlope_pos_of_damping {t m r lo hi : ℝ}
    (hDamping : Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc lo hi)
    (hSlope : ∀ damp ∈ Set.Icc lo hi, 0 < bracketSlopeWithDamping t m r damp) :
    0 < bracketSlope t m r := hSlope _ hDamping

theorem bracketSlope_eq (t m r : ℝ) (hg : 0 < Chain.contact t (m * r)) :
    bracketSlope t m r = pressureSlope t m r * Chain.contact t (m * r) ^ 2 := by
  unfold bracketSlope bracketSlopeWithDamping pressureSlope Chain.pressureSlope
  field_simp [hg.ne']

/-- Evidence for a pressure crossing on the raw contact domain. -/
structure BracketCertificate (t m target lo hi : ℝ) : Prop where
  temperature_pos : 0 < t
  segments_pos : 0 < m
  density_nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  contact : ∀ r ∈ Set.Icc lo hi, 0 < Chain.contact t (m * r)
  lower : bracketResidual t m target lo ≤ 0
  upper : 0 ≤ bracketResidual t m target hi

theorem BracketCertificate.exists_root {t m target lo hi : ℝ}
    (h : BracketCertificate t m target lo hi) :
    ∃ r ∈ Set.Icc lo hi, pressure t m r = target := by
  have hgLo := h.contact lo ⟨le_rfl, h.ordered⟩
  have hgHi := h.contact hi ⟨h.ordered, le_rfl⟩
  have hLo := h.lower
  have hHi := h.upper
  rw [bracketResidual_eq _ _ _ _ hgLo] at hLo
  rw [bracketResidual_eq _ _ _ _ hgHi] at hHi
  exact exists_density_in_bracket t m target lo hi h.ordered h.contact
    (sub_nonpos.mp (nonpos_of_mul_nonpos_left hLo hgLo))
    (sub_nonneg.mp (nonneg_of_mul_nonneg_left hHi hgHi))

theorem bracketSlope_pos_iff {t m r : ℝ} (hg : 0 < Chain.contact t (m * r)) :
    0 < bracketSlope t m r ↔ 0 < deriv (pressure t m) r := by
  rw [bracketSlope_eq _ _ _ hg, (pressure_hasDerivAt t m r hg).deriv]
  exact mul_pos_iff_of_pos_right (pow_pos hg 2)

theorem bracketSlope_neg_iff {t m r : ℝ} (hg : 0 < Chain.contact t (m * r)) :
    bracketSlope t m r < 0 ↔ deriv (pressure t m) r < 0 := by
  rw [bracketSlope_eq _ _ _ hg, (pressure_hasDerivAt t m r hg).deriv]
  have hPos := pow_pos hg 2
  exact ⟨fun h => ((mul_neg_iff.mp h).resolve_left (fun h' => hPos.not_gt h'.2)).1,
    fun h => mul_neg_of_neg_of_pos h hPos⟩

theorem BracketCertificate.unique_root {t m target lo hi : ℝ}
    (h : BracketCertificate t m target lo hi)
    (hSlope : ∀ r ∈ Set.Icc lo hi, 0 < bracketSlope t m r) :
    ∃! r, r ∈ Set.Icc lo hi ∧ pressure t m r = target := by
  have hMono : StrictMonoOn (pressure t m) (Set.Icc lo hi) :=
    strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      (fun r hr => (pressure_hasDerivAt t m r (h.contact r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (bracketSlope_pos_iff (h.contact r (interior_subset hr))).mp
        (hSlope r (interior_subset hr)))
  obtain ⟨r, hr, hTarget⟩ := h.exists_root
  exact ⟨r, ⟨hr, hTarget⟩, fun y hy => hMono.injOn hy.1 hr (hy.2.trans hTarget.symm)⟩

/-- The cleared inequality for a uniform lower bound on the actual pressure slope. -/
@[expose] def ClearedSlopeFloor (t m floor lo hi : ℝ) : Prop :=
  ∀ r ∈ Set.Icc lo hi, floor * Chain.contact t (m * r) ^ 2 ≤ bracketSlope t m r

theorem BracketCertificate.slope_floor {t m target floor lo hi : ℝ}
    (h : BracketCertificate t m target lo hi) (hFloor : ClearedSlopeFloor t m floor lo hi) :
    ∀ r ∈ Set.Icc lo hi, floor ≤ deriv (pressure t m) r := by
  intro r hr
  have hg := h.contact r hr
  have hScaled := hFloor r hr
  rw [bracketSlope_eq _ _ _ hg] at hScaled
  rw [(pressure_hasDerivAt t m r hg).deriv]
  exact le_of_mul_le_mul_right hScaled (pow_pos hg 2)

theorem BracketCertificate.unique_root_of_floor {t m target floor lo hi : ℝ}
    (h : BracketCertificate t m target lo hi) (hPos : 0 < floor)
    (hFloor : ∀ r ∈ Set.Icc lo hi, floor ≤ deriv (pressure t m) r) :
    ∃! r, r ∈ Set.Icc lo hi ∧ pressure t m r = target :=
  h.unique_root fun r hr => (bracketSlope_pos_iff (h.contact r hr)).mpr (hPos.trans_le (hFloor r hr))

/-- Convert a checked pressure residual to a density error using the uniform slope floor. -/
theorem BracketCertificate.density_error_of_residual {t m target floor lo hi r estimate residual : ℝ}
    (h : BracketCertificate t m target lo hi) (hPos : 0 < floor)
    (hFloor : ∀ x ∈ Set.Icc lo hi, floor ≤ deriv (pressure t m) x)
    (hr : r ∈ Set.Icc lo hi) (hRoot : pressure t m r = target)
    (hEstimate : estimate ∈ Set.Icc lo hi)
    (hResidual : |pressure t m estimate - target| ≤ residual) :
    |estimate - r| ≤ residual / floor := by
  have growth {x y : ℝ} (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) (hxy : x ≤ y) :
      floor * (y - x) ≤ pressure t m y - pressure t m x :=
    (convex_Icc (𝕜 := ℝ) lo hi).mul_sub_le_image_sub_of_le_deriv
      (fun z hz => (pressure_hasDerivAt t m z (h.contact z hz)).continuousAt.continuousWithinAt)
      (fun z hz =>
        (pressure_hasDerivAt t m z (h.contact z (interior_subset hz))).differentiableAt
          |>.differentiableWithinAt)
      (fun z hz => hFloor z (interior_subset hz)) x hx y hy hxy
  apply (le_div_iff₀ hPos).mpr
  rw [mul_comm]
  rcases le_total r estimate with hOrder | hOrder
  · rw [abs_of_nonneg (sub_nonneg.mpr hOrder)]
    have hGrowth := growth hr hEstimate hOrder
    rw [hRoot] at hGrowth
    exact hGrowth.trans ((le_abs_self (pressure t m estimate - target)).trans hResidual)
  · rw [abs_sub_comm estimate r, abs_of_nonneg (sub_nonneg.mpr hOrder)]
    have hBound := (growth hEstimate hr hOrder).trans (le_abs_self _)
    rw [hRoot, abs_sub_comm target (pressure t m estimate)] at hBound
    exact hBound.trans hResidual

theorem abs_pressure_residual_le {t m target r residual : ℝ}
    (hg : 0 < Chain.contact t (m * r))
    (hBound : |bracketResidual t m target r| ≤ residual * Chain.contact t (m * r)) :
    |pressure t m r - target| ≤ residual := by
  rw [bracketResidual_eq _ _ _ _ hg, abs_mul, abs_of_pos hg] at hBound
  exact le_of_mul_le_mul_right hBound hg

namespace BracketChecker

/-- A rational square-root enclosure. -/
theorem sqrt_mem {t lower upper : ℝ}
    (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hlo : lower ^ 2 ≤ t) (hhi : t ≤ upper ^ 2) :
    Real.sqrt t ∈ Set.Icc lower upper := by
  rw [Set.mem_Icc]
  exact ⟨(Real.le_sqrt hl (le_trans (sq_nonneg _) hlo)).mpr hlo,
    (Real.sqrt_le_iff).mpr ⟨hu, hhi⟩⟩

@[expose] noncomputable def taylor (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 14, (x / 4) ^ k / k.factorial

@[expose] noncomputable def remainder (x : ℝ) : ℝ :=
  |x / 4| ^ 14 * (↑(Nat.succ 14) / (↑(Nat.factorial 14) * ↑(14 : ℕ) : ℝ))

theorem exp_mem {x lower upper : ℝ} (hx : |x / 4| ≤ 1)
    (hNonneg : 0 ≤ taylor x - remainder x)
    (hLower : lower ≤ (taylor x - remainder x) ^ 4)
    (hUpper : (taylor x + remainder x) ^ 4 ≤ upper) :
    Real.exp x ∈ Set.Icc lower upper := by
  have h := abs_le.mp (Real.exp_bound hx (n := 14) (by decide))
  change -remainder x ≤ Real.exp (x / 4) - taylor x ∧
    Real.exp (x / 4) - taylor x ≤ remainder x at h
  have hPow : Real.exp x = Real.exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hPow]
  exact ⟨hLower.trans (pow_le_pow_left₀ hNonneg (by linarith [h.1]) _),
    (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [h.2]) _).trans hUpper⟩

/-- Certify a supplied rational enclosure for the damping factor at an endpoint. -/
macro "check_damping" : tactic =>
  `(tactic| (apply exp_mem <;> norm_num [taylor, remainder, Finset.sum_range_succ, Nat.factorial]))

/-- Extend pointwise exponential enclosures to a nonnegative density bracket. -/
theorem damping_mem_on {m lo hi r lower upper lowerAtLo upperAtHi : ℝ}
    (hm : 0 ≤ m) (hlo : 0 ≤ lo) (hr : r ∈ Set.Icc lo hi)
    (hAtLo : Real.exp (-(3 * (m * lo) ^ 2)) ∈ Set.Icc lowerAtLo upper)
    (hAtHi : Real.exp (-(3 * (m * hi) ^ 2)) ∈ Set.Icc lower upperAtHi) :
    Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc lower upper := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hm hlo) (mul_le_mul_of_nonneg_left hr.1 hm) 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg hm (hlo.trans hr.1))
    (mul_le_mul_of_nonneg_left hr.2 hm) 2
  exact ⟨hAtHi.1.trans (Real.exp_le_exp.mpr (by linarith)),
    (Real.exp_le_exp.mpr (by linarith)).trans hAtLo.2⟩

/-- Taylor enclosures with exact endpoints, generated from the damping argument. -/
theorem exp_taylor_mem {x : ℝ} (hx : |x / 4| ≤ 1)
    (hNonneg : 0 ≤ taylor x - remainder x) :
    Real.exp x ∈ Set.Icc ((taylor x - remainder x) ^ 4) ((taylor x + remainder x) ^ 4) :=
  exp_mem hx hNonneg le_rfl le_rfl

/-- Use fresh Taylor enclosures at both endpoints of the current subinterval. -/
theorem damping_taylor_mem_on {m lo hi r : ℝ} (hm : 0 ≤ m) (hlo : 0 ≤ lo)
    (hr : r ∈ Set.Icc lo hi)
    (hloExp : |(-(3 * (m * lo) ^ 2)) / 4| ≤ 1)
    (hloTaylor : 0 ≤ taylor (-(3 * (m * lo) ^ 2)) - remainder (-(3 * (m * lo) ^ 2)))
    (hhiExp : |(-(3 * (m * hi) ^ 2)) / 4| ≤ 1)
    (hhiTaylor : 0 ≤ taylor (-(3 * (m * hi) ^ 2)) - remainder (-(3 * (m * hi) ^ 2))) :
    Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc
      ((taylor (-(3 * (m * hi) ^ 2)) - remainder (-(3 * (m * hi) ^ 2))) ^ 4)
      ((taylor (-(3 * (m * lo) ^ 2)) + remainder (-(3 * (m * lo) ^ 2))) ^ 4) :=
  damping_mem_on hm hlo hr (exp_taylor_mem hloExp hloTaylor) (exp_taylor_mem hhiExp hhiTaylor)

theorem clearedFloor_of_damping {t m r floor lo hi : ℝ}
    (hDamping : Real.exp (-(3 * (m * r) ^ 2)) ∈ Set.Icc lo hi)
    (hFloor : ∀ damp ∈ Set.Icc lo hi,
      floor * Chain.contact t (m * r) ^ 2 ≤ bracketSlopeWithDamping t m r damp) :
    floor * Chain.contact t (m * r) ^ 2 ≤ bracketSlope t m r :=
  hFloor _ hDamping

theorem clearedFloor_split {t m floor lo hi : ℝ}
    (hLeft : ClearedSlopeFloor t m floor lo ((lo + hi) / 2))
    (hRight : ClearedSlopeFloor t m floor ((lo + hi) / 2) hi) :
    ClearedSlopeFloor t m floor lo hi := by
  intro r hr
  rcases le_total r ((lo + hi) / 2) with h | h
  · exact hLeft r ⟨hr.1, h⟩
  · exact hRight r ⟨h, hr.2⟩

-- `norm_num` writes exact real rationals as quotients of natural literals.
-- Give interval arithmetic a rule for that representation.
@[expose] def literalDivInterval (n d prec : ℕ) : Inclusion.Interval Dyadic :=
  if d = 0 then Inclusion.Interval.singleton ((0 : ℕ) : Dyadic)
  else Inclusion.IntervalDyadicReal.natDiv n d prec

theorem numeralDiv_mem (n d prec : ℕ) :
    (OfNat.ofNat n : ℝ) / OfNat.ofNat d ∈ literalDivInterval n d prec := by
  rw [Semiring.toGrindSemiring_ofNat (α := ℝ) n, Semiring.toGrindSemiring_ofNat (α := ℝ) d,
    literalDivInterval]
  split_ifs with hd
  · rw [hd, Nat.cast_zero, div_zero]
    simpa only [Nat.cast_zero] using (Inclusion.IntervalDyadicReal.natCast_mem 0)
  · exact Inclusion.IntervalDyadicReal.natDiv_mem n prec (Nat.pos_of_ne_zero hd)

open Lean Meta Inclusion in
@[inclusion_ext((_ : ℝ) / (_ : ℝ))]
public meta def literalDivExtension : InclusionExt where
  family := `interval_dyadic_real
  derive e := do
    let_expr HDiv.hDiv _ _ _ _ numerator denominator := e | failure
    let_expr OfNat.ofNat _ n _ := numerator | failure
    let_expr OfNat.ofNat _ d _ := denominator | failure
    let prec ← InclusionM.getParam `prec
    let args := #[n, d, prec]
    return ⟨← mkAppM ``literalDivInterval args, ← mkAppM ``numeralDiv_mem args⟩

theorem contact_eq_polynomial (t s : ℝ) :
    Chain.contact t s = Chain.contactFromCoefficients (Chain.contactCoefficients (1 / t)) s := by
  unfold Chain.contact
  rfl

theorem contactSlope_eq_polynomial (t s : ℝ) :
    Chain.contactSlope t s = Chain.contactDerivative Nat.cast (Chain.contactCoefficients (1 / t)) s := by
  unfold Chain.contactSlope
  rfl

theorem contactCurvature_eq_polynomial (t s : ℝ) :
    Chain.contactCurvature t s =
      JZG.densitySeries s 1 (Chain.differentiatedCoefficients Nat.cast
        (Chain.differentiatedCoefficients Nat.cast (Chain.contactCoefficients (1 / t)) 0).tail 0) 0 := by
  unfold Chain.contactCurvature
  rfl

theorem residualPressure_eq_series (t s : ℝ) :
    JZG.residualPressure t s = JZG.residualPressureFromCoefficients s (JZG.damping Real.exp s)
      (JZG.polynomialCoefficients Real.sqrt t) (JZG.dampedCoefficients t) := by
  unfold JZG.residualPressure
  rfl

/-- Normalize the EOS and check an inequality using rational interval hypotheses. -/
macro "check_eos_interval" : tactic => do
  let precision := Lean.mkIdent `prec
  `(tactic| (
    norm_num [bracketResidual, bracketSlope, bracketSlopeWithDamping, referenceSlope, seriesSlope,
      residualPressure_eq_series, JZG.residualPressureFromCoefficients, JZG.damping,
      JZG.polynomialCoefficients, JZG.dampedCoefficients, JZG.densitySeries,
      contact_eq_polynomial, contactSlope_eq_polynomial, contactCurvature_eq_polynomial,
      Chain.contactFromCoefficients, Chain.contactCoefficients,
      Chain.contactDerivative, Chain.differentiatedCoefficients]
    all_goals dyadic_interval +kernel [$precision:ident := 64]))

/-- Verify the contact domain and the ascending endpoint pressure crossing. -/
macro "check_density_bracket" " using " hs:term ", " hlo:term ", " hhi:term : tactic =>
  `(tactic| (
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro r hr
      check_eos_interval
    · have hSqrt := $hs
      have hDamping := $hlo
      norm_num at hSqrt hDamping
      simp only [← Set.mem_Icc] at hSqrt hDamping
      check_eos_interval
    · have hSqrt := $hs
      have hDamping := $hhi
      norm_num at hSqrt hDamping
      simp only [← Set.mem_Icc] at hSqrt hDamping
      check_eos_interval))

/-- Verify strict positivity of the cleared pressure slope on a density bracket. -/
macro "check_density_slope" " using " hs:term ", " hlo:term ", " hhi:term : tactic =>
  `(tactic| (
    intro r hr
    have hSqrt := $hs
    have hDamping := damping_mem_on (by norm_num) (by norm_num) hr $hlo $hhi
    refine bracketSlope_pos_of_damping hDamping ?_
    intro damp hDamp
    norm_num at hSqrt
    simp only [← Set.mem_Icc] at hSqrt
    check_eos_interval))

/-- Try one interval before bisecting, with a maximum subdivision depth. -/
syntax "check_cleared_slope" " using " term ", " term " depth " num : tactic

macro_rules
  | `(tactic| check_cleared_slope using $hs:term, $hm:term depth $levels:num) => do
    let leaf ← `(tactic| (
      intro r hr
      have hSqrt := $hs
      have hDamping := damping_taylor_mem_on $hm (by norm_num) hr
        (by norm_num) (by norm_num [taylor, remainder, Finset.sum_range_succ, Nat.factorial])
        (by norm_num) (by norm_num [taylor, remainder, Finset.sum_range_succ, Nat.factorial])
      refine clearedFloor_of_damping hDamping ?_
      intro damp hDamp
      clear hDamping
      norm_num [taylor, remainder, Finset.sum_range_succ, Nat.factorial] at hDamp
      norm_num at hSqrt hr
      simp only [← Set.mem_Icc] at hSqrt hDamp hr
      check_eos_interval
      done))
    if levels.getNat == 0 then
      return leaf
    let next := Lean.Syntax.mkNumLit (toString (levels.getNat - 1))
    `(tactic| first
      | ($leaf:tactic)
      | (apply clearedFloor_split
         all_goals check_cleared_slope using $hs, $hm depth $next:num))

/-- Certify a pressure-slope floor using a bracket certificate and bounded subdivision. -/
macro "check_density_slope_floor" " using " bracket:term ", " hs:term " depth " levels:num : tactic =>
  `(tactic| (
    apply BracketCertificate.slope_floor $bracket
    check_cleared_slope using $hs, (le_of_lt (BracketCertificate.segments_pos $bracket))
      depth $levels:num))

/-- Check a pressure residual at an exact density inside the certified bracket. -/
macro "check_pressure_residual" " using " bracket:term ", " hs:term ", " hd:term : tactic =>
  `(tactic| (
    refine abs_pressure_residual_le (BracketCertificate.contact $bracket _ (by norm_num [Set.mem_Icc])) ?_
    have hSqrt := $hs
    have hDamping := $hd
    norm_num at hSqrt hDamping
    simp only [← Set.mem_Icc] at hSqrt hDamping
    check_eos_interval))

end BracketChecker
end LeanSAFT.SoftSAFT
