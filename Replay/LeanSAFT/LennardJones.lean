module

public import LeanSAFT.Evaluation
public import LeanSAFT.Helmholtz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-! Thermodynamic consistency of the published Johnson–Zollweg–Gubbins
Lennard–Jones monomer correlation. Coefficients are held fixed while
differentiating in density. -/

namespace LeanSAFT.JZG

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

private theorem densitySeries_shift (a : List ℝ) (density : ℝ) (step n shift : Nat) :
    densitySeries density step a (n + shift) =
      density ^ shift * densitySeries density step a n := by
  induction a generalizing n with
  | nil => simp [densitySeries]
  | cons head tail ih =>
    simp only [densitySeries]
    rw [show n + shift + step = n + step + shift by omega, ih, pow_add]
    ring

/-- Residual Helmholtz energy per particle, divided by k_B T. -/
noncomputable def alphaResidual (temperature density : ℝ) : ℝ :=
  (polynomialEnergy Nat.cast density (polynomialCoefficients Real.sqrt temperature) 1
    + dampedEnergy Nat.cast density (damping Real.exp density) (dampedCoefficients temperature) 0)
    / temperature

/-- The real-number specialization of the pressure formula used by the executable. -/
noncomputable def pressure (temperature density : ℝ) : ℝ :=
  pressureFromCoefficients temperature density (damping Real.exp density)
    (polynomialCoefficients Real.sqrt temperature) (dampedCoefficients temperature)

noncomputable def residualPressure (temperature density : ℝ) : ℝ :=
  residualPressureFromCoefficients density (damping Real.exp density)
    (polynomialCoefficients Real.sqrt temperature) (dampedCoefficients temperature)

theorem pressure_eq_ideal_add_residual (temperature density : ℝ) :
    pressure temperature density = density * temperature + residualPressure temperature density := by
  simp only [pressure, residualPressure, pressureFromCoefficients]

private theorem alphaResidual_hasDerivAt (temperature density : ℝ) :
    HasDerivAt (alphaResidual temperature)
      ((densitySeries density 1 (polynomialCoefficients Real.sqrt temperature) 0
        + damping Real.exp density * densitySeries density 2 (dampedCoefficients temperature) 1)
        / temperature) density :=
  ((polynomialEnergy_hasDerivAt _ density 0).add
    (dampedEnergy_hasDerivAt _ density 0)).div_const temperature

theorem alphaResidual_differentiableAt (temperature density : ℝ) :
    DifferentiableAt ℝ (alphaResidual temperature) density :=
  (alphaResidual_hasDerivAt temperature density).differentiableAt

/-- Differentiating the published residual Helmholtz correlation gives the
    published pressure correlation, including its ideal-gas term. -/
theorem pressure_fromHelmholtz (temperature density : ℝ) (hTemperature : temperature ≠ 0) :
    pressure temperature density =
      pressureFromResidualSlope temperature density (deriv (alphaResidual temperature) density) := by
  let a := polynomialCoefficients Real.sqrt temperature
  let b := dampedCoefficients temperature
  change pressureFromCoefficients temperature density (damping Real.exp density) a b =
    pressureFromResidualSlope temperature density (deriv (alphaResidual temperature) density)
  rw [(alphaResidual_hasDerivAt temperature density).deriv]
  unfold pressureFromCoefficients residualPressureFromCoefficients pressureFromResidualSlope
  have ha : densitySeries density 1 a 2 = density ^ 2 * densitySeries density 1 a 0 :=
    densitySeries_shift a density 1 0 2
  have hb : densitySeries density 2 b 3 = density ^ 2 * densitySeries density 2 b 1 :=
    densitySeries_shift b density 2 1 2
  rw [ha, hb]
  field_simp
  ring

theorem residualPressure_fromHelmholtz (temperature density : ℝ) (hTemperature : temperature ≠ 0) :
    residualPressure temperature density =
      temperature * density ^ 2 * deriv (alphaResidual temperature) density := by
  have h := pressure_fromHelmholtz temperature density hTemperature
  rw [pressure_eq_ideal_add_residual] at h
  unfold pressureFromResidualSlope at h
  have hExpanded : density * temperature + residualPressure temperature density =
      density * temperature + temperature * density ^ 2 * deriv (alphaResidual temperature) density :=
    h.trans (by ring)
  exact add_left_cancel hExpanded

end LeanSAFT.JZG
