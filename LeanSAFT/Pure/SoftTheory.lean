module

public import LeanSAFT.Pure.SoftSAFT
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Soft-SAFT pressure from the full residual Helmholtz derivative

At fixed T, m, q and w are constants. The proof differentiates every
Gaussian moment and both density polynomials, including the derivative
of the association integral inside the mass-action solution.
-/

public section

namespace LeanSAFT.Pure.Soft.JZG

private theorem polynomialEnergy_hasDerivAt (a : List ℝ) (density : ℝ) (n : Nat) :
    HasDerivAt (fun r : ℝ => polynomialEnergy Nat.cast r a (n + 1))
      (densitySeries density 1 a n) density := by
  induction a generalizing n with
  | nil => simpa [polynomialEnergy, densitySeries] using hasDerivAt_const density (0 : ℝ)
  | cons head tail ih =>
    simp only [polynomialEnergy, densitySeries]
    have hTerm := (hasDerivAt_pow (n + 1) density).const_mul
      (head / ((n + 1 : Nat) : ℝ))
    convert hTerm.fun_add (ih (n + 1)) using 1
    simp only [Nat.add_sub_cancel]
    have hn : ((n + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp

private theorem damping_hasDerivAt (density : ℝ) :
    HasDerivAt (damping Real.exp) (damping Real.exp density * (-6 * density)) density := by
  have hExponent := ((hasDerivAt_pow 2 density).const_mul (3 : ℝ)).fun_neg
  convert hExponent.exp using 1 <;> try rfl
  simp only [damping, Nat.cast_ofNat, show (2 : Nat) - 1 = 1 by decide, pow_one]
  ring

/-- G_(n+1)'(ρ*) = F(ρ*) (ρ*)^(2n+1). The recurrence cancels the terms
    from differentiating the previous moment and the density power. -/
private theorem gaussianMoment_hasDerivAt (density : ℝ) (n : Nat) :
    HasDerivAt (fun r : ℝ => gaussianMoment Nat.cast r (damping Real.exp r) n)
      (damping Real.exp density * density ^ (2 * n + 1)) density := by
  have hDamping := damping_hasDerivAt density
  induction n with
  | zero =>
    simp only [gaussianMoment, Nat.mul_zero, Nat.zero_add, pow_one]
    convert (hDamping.const_sub 1).div_const 6 using 1
    ring
  | succ n ih =>
    simp only [gaussianMoment]
    have hPower := hasDerivAt_pow (2 * (n + 1)) density
    convert ((ih.const_mul (2 * ((n + 1 : Nat) : ℝ))).fun_sub
      (hDamping.fun_mul hPower)).div_const 6 using 1
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    simp only [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    ring

private theorem dampedEnergy_hasDerivAt (b : List ℝ) (density : ℝ) (n : Nat) :
    HasDerivAt (fun r : ℝ => dampedEnergy Nat.cast r (damping Real.exp r) b n)
      (damping Real.exp density * densitySeries density 2 b (2 * n + 1)) density := by
  induction b generalizing n with
  | nil => simpa [dampedEnergy, densitySeries] using hasDerivAt_const density (0 : ℝ)
  | cons head tail ih =>
    simp only [dampedEnergy, densitySeries]
    convert ((gaussianMoment_hasDerivAt density n).const_mul head).fun_add
      (ih (n + 1)) using 1
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega]
    ring


theorem monomer_hasDerivAt (t s : ℝ) :
    HasDerivAt (monomer t) (monomerSlope t s) s :=
  ((polynomialEnergy_hasDerivAt (polynomialCoefficients Real.sqrt t) s 0).add
    (dampedEnergy_hasDerivAt (dampedCoefficients t) s 0)).div_const t

end LeanSAFT.Pure.Soft.JZG

namespace LeanSAFT.Pure.Soft

open Chain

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

private theorem densitySeriesFromZero_hasDerivAt (a : List ℝ) (s : ℝ) :
    HasDerivAt (fun r => JZG.densitySeries r 1 a 0)
      (JZG.densitySeries s 1 (differentiatedCoefficients Nat.cast a.tail 0) 0) s := by
  cases a with
  | nil => simpa [JZG.densitySeries, differentiatedCoefficients] using hasDerivAt_const s (0 : ℝ)
  | cons head tail =>
    simpa [JZG.densitySeries] using (densitySeries_hasDerivAt tail s 0).const_add head


theorem integral_hasDerivAt (t s : ℝ) :
    HasDerivAt (integral t) (integralSlope t s) s :=
  (densitySeriesFromZero_hasDerivAt (bondingCoefficients t) s).div_const 38400

theorem energy_hasDerivAt {m t q' w' c : ℝ}
    (hg : 0 < contact t (q' * c)) (hk : 0 ≤ bond t q' w' c) :
    HasDerivAt (energy m t q' w') (slope m t q' w' c) c := by
  have hs : HasDerivAt (fun z => q' * z) q' c := by
    simpa using (hasDerivAt_id' c).const_mul q'
  have hw : HasDerivAt (fun z => w' * z) w' c := by
    simpa using (hasDerivAt_id' c).const_mul w'
  have hl := ((JZG.monomer_hasDerivAt t _).comp c hs).const_mul m
  have hc := (((contact_hasDerivAt t _).comp c hs).log hg.ne').const_mul (1 - m)
  have hb := hw.mul ((integral_hasDerivAt t _).comp c hs)
  have ha := (alphaFromCoupling_hasDerivAt hk).comp c hb
  exact (hl.add hc).add ha

theorem pressure_fromHelmholtz {m σ ε εAB volume T c : ℝ}
    (hg : 0 < contact (T/ε) (q m σ * c))
    (hk : 0 ≤ bond (T/ε) (q m σ) (w εAB volume T) c) :
    pressure m σ ε εAB volume T c =
      TH02.Formula.p gasConstant T c (deriv (alpha m σ ε εAB volume T) c) := by
  exact congrArg (TH02.Formula.p gasConstant T c)
    (energy_hasDerivAt (m := m) hg hk).deriv.symm

end LeanSAFT.Pure.Soft
