module

public import LeanSAFT.LennardJones
public import LeanSAFT.Chain
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.SoftSAFT

/-- Pure nonassociating soft-SAFT with the raw JZG and LJ contact fits.
    The input density counts molecules; the reference fit counts segments. -/
noncomputable def alpha (temperature segments r : ℝ) : ℝ :=
  alphaFromParts segments (JZG.alphaResidual temperature (segments * r))
    (Chain.alpha temperature segments r)

noncomputable def pressure (temperature segments r : ℝ) : ℝ :=
  pressureFromParts temperature r (JZG.residualPressure temperature (segments * r))
    (Chain.pressureContribution temperature segments r)

theorem alpha_at_monomer (temperature r : ℝ) :
    alpha temperature 1 r = JZG.alphaResidual temperature r := by
  simp [alpha, alphaFromParts, Chain.alpha_at_monomer]

theorem pressure_at_monomer (temperature r : ℝ) :
    pressure temperature 1 r = JZG.pressure temperature r := by
  simp [pressure, pressureFromParts, Chain.pressure_at_monomer,
    JZG.pressure_eq_ideal_add_residual]

/-- The assembled pressure follows from the derivative of the combined energy.
    The chain logarithm is taken on its physical domain. -/
theorem pressure_fromHelmholtz (temperature segments r : ℝ) (hT : temperature ≠ 0)
    (hg : 0 < Chain.contact temperature (segments * r)) :
    pressure temperature segments r =
      pressureFromResidualSlope temperature r (deriv (alpha temperature segments) r) := by
  have hJZG := (JZG.alphaResidual_differentiableAt temperature (segments * r)).hasDerivAt
  have hReference := (hJZG.comp r (hasDerivAt_const_mul segments)).const_mul segments
  have hChain := Chain.alpha_hasDerivAt temperature segments r hg
  have hTotal : HasDerivAt (alpha temperature segments)
      (segments * (deriv (JZG.alphaResidual temperature) (segments * r) * segments)
        + Chain.alphaSlope temperature segments r) r :=
    hReference.fun_add hChain
  unfold pressure pressureFromParts pressureFromResidualSlope
  rw [hTotal.deriv, JZG.residualPressure_fromHelmholtz _ _ hT,
    Chain.pressure_fromHelmholtz _ _ _ hg, hChain.deriv]
  ring

end LeanSAFT.SoftSAFT
