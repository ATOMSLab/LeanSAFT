module

public import LeanSAFT.BracketChecker
public import Init.Data.Dyadic.Inv
public meta import Mathlib.Tactic.Inclusion.ExtensionAPI.Attr
import Mathlib.Tactic.Positivity

/-! Finite dyadic enclosures for the transcendental factors in the pressure checks. -/

@[expose] public section

namespace LeanSAFT.PressureInterval

open Inclusion Inclusion.IntervalDyadicReal SoftSAFT.BracketChecker

def precision : Nat := 48

private theorem toReal_zero : (0 : Dyadic).toReal = 0 :=
  map_zero Dyadic.toRealAddMonoidHom

-- Horner evaluation keeps the exponential check in dyadic arithmetic.
def expSeries (x : Dyadic) : ℕ → ℕ → Interval Dyadic
  | 0, _ => Interval.singleton 0
  | n + 1, k => (rat (1 / k.factorial : ℚ) precision).add
      ((Interval.singleton x).mul (expSeries x n (k + 1)))

private noncomputable def realSeries (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => 1 / k.factorial + x * realSeries x n (k + 1)

private theorem expSeries_mem (x : Dyadic) (n k : ℕ) :
    realSeries x.toReal n k ∈ expSeries x n k := by
  induction n generalizing k with
  | zero => exact ofNat_mem 0
  | succ n ih =>
    apply Inclusion.IntervalDyadicReal.add_mem
    · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        ratCast_mem (1 / k.factorial : ℚ) precision
    · exact Inclusion.IntervalDyadicReal.mul_mem (Interval.mem_map_singleton x Dyadic.toReal) (ih (k + 1))

private theorem realSeries_eq_taylor (y : ℝ) : realSeries (y / 4) 14 0 = taylor y := by
  norm_num [realSeries, taylor, Finset.sum_range_succ, Nat.factorial]
  ring

private theorem step_three : (Dyadic.step 3).toReal = 1 / 8 := by
  unfold Dyadic.toReal
  rw [show (Dyadic.step 3).toRat = 1 / 8 by decide +kernel]
  norm_num

private theorem step_fortyfour : (Dyadic.step 44).toReal = 1 / 17592186044416 := by
  unfold Dyadic.toReal
  rw [show (Dyadic.step 44).toRat = 1 / 17592186044416 by decide +kernel]
  norm_num

/-- Enclose the exponential by Taylor approximation of exp(x/8), then raise
    to the eighth power. The remainder is uniform for |x| ≤ 5. -/
def expPoint (x : Dyadic) : Interval Dyadic :=
  if -5 ≤ x ∧ x ≤ 5 then
    ((expSeries (x * Dyadic.step 3) 14 0).add
      (Interval.Icc (-(Dyadic.step 44) : Dyadic) (Dyadic.step 44))).pow 8
  else Interval.univ Dyadic

private theorem expPoint_mem (x : Dyadic) : Real.exp x.toReal ∈ expPoint x := by
  unfold expPoint
  split
  next h =>
    have hNegFive : (-5 : Dyadic).toReal = -5 := by
      rw [show (-5 : Dyadic).toReal = -((5 : Dyadic).toReal) by simp [Dyadic.toReal],
        Dyadic.toReal_ofNat]
    have hLo : (-5 : ℝ) ≤ x.toReal := by
      rw [← hNegFive]
      exact Dyadic.toReal_le_toReal.mpr h.1
    have hHi : x.toReal ≤ (5 : ℝ) := by
      simpa using Dyadic.toReal_le_toReal.mpr h.2
    let y := x.toReal / 2
    have hArg : |y / 4| ≤ 5 / 8 := abs_le.mpr
      ⟨by dsimp [y]; linarith only [hLo], by dsimp [y]; linarith only [hHi]⟩
    have hb := abs_le.mp (Real.exp_bound (hArg.trans (by norm_num)) (n := 14) (by decide))
    change -remainder y ≤ Real.exp (y / 4) - taylor y ∧
      Real.exp (y / 4) - taylor y ≤ remainder y at hb
    have hRem : remainder y ≤ (Dyadic.step 44).toReal := by
      unfold remainder
      rw [step_fortyfour]
      apply (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hArg 14) (by positivity)).trans
      norm_num [Nat.factorial]
    have he : Real.exp x.toReal = Real.exp (y / 4) ^ 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [y]
      ring
    have hSeries := expSeries_mem (x * Dyadic.step 3) 14 0
    rw [Dyadic.toReal_mul, step_three, show x.toReal * (1 / 8) = y / 4 by dsimp [y]; ring,
      realSeries_eq_taylor] at hSeries
    have hError : Real.exp (y / 4) - taylor y ∈
        (Interval.Icc (-(Dyadic.step 44) : Dyadic) (Dyadic.step 44) : Interval Dyadic) := by
      apply Interval.mem_map_Icc Dyadic.toReal
      · have hNeg : (-(Dyadic.step 44)).toReal = -(Dyadic.step 44).toReal := by simp [Dyadic.toReal]
        rw [hNeg]
        linarith only [hb.1, hRem]
      · exact hb.2.trans hRem
    rw [he]
    apply Inclusion.IntervalDyadicReal.pow_mem 8
    have hSum := Inclusion.IntervalDyadicReal.add_mem hSeries hError
    have hEq : taylor y + (Real.exp (y / 4) - taylor y) = Real.exp (y / 4) := by ring
    rwa [hEq] at hSum
  · exact Interval.mem_map_univ Dyadic.toReal _

/-- Enclose a monotone real function by its enclosures at the two endpoints. -/
def monotoneBounds (point : Dyadic → Interval Dyadic) (I : Interval Dyadic) : Interval Dyadic :=
  match I with
  | ⟨some lo, some hi⟩ => ⟨(point lo).lb, (point hi).ub⟩
  | _ => Interval.univ Dyadic

private theorem mem_monotoneBounds {f : ℝ → ℝ} {point : Dyadic → Interval Dyadic}
    (hf : Monotone f) (hPoint : ∀ d, f d.toReal ∈ point d)
    {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) : f x ∈ monotoneBounds point I := by
  match I with
  | ⟨some lo, some hi⟩ =>
    have h : x ∈ Set.Icc lo.toReal hi.toReal :=
      ⟨WithBot.coe_le_coe.mp hx.1, WithTop.coe_le_coe.mp hx.2⟩
    exact ⟨(hPoint lo).1.trans (WithBot.coe_le_coe.mpr (hf h.1)),
      (WithTop.coe_le_coe.mpr (hf h.2)).trans (hPoint hi).2⟩
  | ⟨⊥, ⊤⟩ | ⟨⊥, some _⟩ | ⟨some _, ⊤⟩ => exact Interval.mem_map_univ Dyadic.toReal _

@[inclusion_op interval_dyadic_real]
theorem exp_mem {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) :
    Real.exp x ∈ monotoneBounds expPoint I :=
  mem_monotoneBounds Real.exp_monotone expPoint_mem hx

/-- Propose dyadic square-root endpoints and verify the two square inequalities. -/
def sqrtPoint (x : Dyadic) : Interval Dyadic :=
  let n := Nat.sqrt (x.toRat * (2 : ℚ) ^ (2 * precision)).floor.toNat
  let lo := Dyadic.ofIntWithPrec n precision
  let hi := lo + Dyadic.step precision
  if 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ x ∧ x ≤ hi ^ 2 then
    Interval.Icc lo hi
  else Interval.univ Dyadic

private theorem sqrtPoint_mem (x : Dyadic) : Real.sqrt x.toReal ∈ sqrtPoint x := by
  unfold sqrtPoint
  dsimp only
  split
  next h =>
    have hS := SoftSAFT.BracketChecker.sqrt_mem (t := x.toReal)
      (by simpa only [toReal_zero] using Dyadic.toReal_le_toReal.mpr h.1)
      (by simpa only [toReal_zero] using Dyadic.toReal_le_toReal.mpr h.2.1)
      (by rw [← Dyadic.toReal_pow]; exact Dyadic.toReal_le_toReal.mpr h.2.2.1)
      (by rw [← Dyadic.toReal_pow]; exact Dyadic.toReal_le_toReal.mpr h.2.2.2)
    exact Interval.mem_map_Icc Dyadic.toReal hS.1 hS.2
  · exact Interval.mem_map_univ Dyadic.toReal _

@[inclusion_op interval_dyadic_real]
theorem sqrt_mem_interval {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) :
    Real.sqrt x ∈ monotoneBounds sqrtPoint I :=
  mem_monotoneBounds Real.sqrt_monotone sqrtPoint_mem hx

/-- Positive reciprocal, kept separate from literal fractions in the reifier. -/
noncomputable def positiveReciprocal (x : ℝ) : ℝ := x⁻¹

def reciprocalBounds (I : Interval Dyadic) : Interval Dyadic :=
  match I with
  | ⟨some lo, some hi⟩ =>
    if 0 < lo ∧ 0 < hi then
      Interval.Icc (hi.invAtPrec precision) (lo.invAtPrec precision + Dyadic.step precision)
    else Interval.univ Dyadic
  | _ => Interval.univ Dyadic

@[inclusion_op interval_dyadic_real]
theorem positiveReciprocal_mem {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) :
    positiveReciprocal x ∈ reciprocalBounds I := by
  match I with
  | ⟨some lo, some hi⟩ =>
    have h : x ∈ Set.Icc lo.toReal hi.toReal :=
      ⟨WithBot.coe_le_coe.mp hx.1, WithTop.coe_le_coe.mp hx.2⟩
    change x⁻¹ ∈ _
    simp only [reciprocalBounds]
    split
    next hp =>
      have hlo : 0 < lo.toReal := by simpa only [toReal_zero] using Dyadic.toReal_lt_toReal.mpr hp.1
      have hhi : 0 < hi.toReal := by simpa only [toReal_zero] using Dyadic.toReal_lt_toReal.mpr hp.2
      have hLower := Dyadic.toReal_le_toReal.mpr (Dyadic.invAtPrec_mul_le_one hp.2 precision)
      have hUpper := Dyadic.toReal_lt_toReal.mpr (Dyadic.one_lt_invAtPrec_add_inc_mul hp.1 precision)
      have hOne : (1 : Dyadic).toReal = 1 := by
        unfold Dyadic.toReal
        rw [show (1 : Dyadic).toRat = 1 by decide +kernel, Rat.cast_one]
      rw [Dyadic.toReal_mul, hOne] at hLower
      rw [Dyadic.toReal_mul, Dyadic.ofIntWithPrec_one, hOne] at hUpper
      have hl : (hi.invAtPrec precision).toReal ≤ hi.toReal⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hhi).mpr (by simpa using hLower)
      have hu : lo.toReal⁻¹ ≤ (lo.invAtPrec precision + Dyadic.step precision).toReal := by
        rw [← one_div]
        exact (div_le_iff₀ hlo).mpr (by simpa using hUpper.le)
      exact Interval.mem_map_Icc Dyadic.toReal
        (hl.trans (inv_anti₀ (hlo.trans_le h.1) h.2)) ((inv_anti₀ hlo h.1).trans hu)
    · exact Interval.mem_map_univ Dyadic.toReal _
  | ⟨⊥, ⊤⟩ | ⟨⊥, some _⟩ | ⟨some _, ⊤⟩ => exact Interval.mem_map_univ Dyadic.toReal _

end LeanSAFT.PressureInterval
