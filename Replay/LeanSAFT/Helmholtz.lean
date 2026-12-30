module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT

/-- Pressure in reduced units from the density slope of A_res/(Nk_B T),
    with temperature and model parameters held fixed. -/
@[expose] noncomputable def pressureFromResidualSlope (temperature density slope : ℝ) : ℝ :=
  density * temperature * (1 + density * slope)

/-- The ideal term at fixed temperature is log(density), up to an additive constant.
    Substituting its derivative into T ρ² ∂α/∂ρ yields the residual-pressure rule. -/
theorem totalHelmholtz_pressure {alpha : ℝ → ℝ} {density slope : ℝ}
    (hDensity : density ≠ 0) (hAlpha : HasDerivAt alpha slope density)
    (temperature : ℝ) :
    temperature * density ^ 2 * deriv (fun r => Real.log r + alpha r) density =
      pressureFromResidualSlope temperature density slope := by
  have hTotal : HasDerivAt (fun r => Real.log r + alpha r) (density⁻¹ + slope) density :=
    (Real.hasDerivAt_log hDensity).add hAlpha
  rw [hTotal.deriv]
  unfold pressureFromResidualSlope
  field_simp

end LeanSAFT
