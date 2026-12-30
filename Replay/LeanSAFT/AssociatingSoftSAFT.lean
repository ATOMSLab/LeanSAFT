module

public import LeanSAFT.Association
public import LeanSAFT.Gibbs
public import LeanSAFT.Coexistence
import all LeanSAFT.Association
import all LeanSAFT.SoftSAFT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.AssociatingSoftSAFT

/-- Full residual Helmholtz energy for the symmetric two-site pure-fluid model. -/
@[expose] noncomputable def alpha (t m scale r : ℝ) : ℝ :=
  SoftSAFT.alpha t m r + Association.alpha t m scale r

/-- Total reduced pressure with the symmetric two-site association contribution. -/
@[expose] noncomputable def pressure (t m scale r : ℝ) : ℝ :=
  SoftSAFT.pressure t m r + Association.pressure t m scale r

theorem pressure_fromHelmholtz (t m scale r : ℝ) (ht : t ≠ 0)
    (hg : 0 < Chain.contact t (m * r)) (hk : 0 ≤ Association.coupling t m scale r) :
    pressure t m scale r = pressureFromResidualSlope t r (deriv (alpha t m scale) r) := by
  have hRef := ((JZG.alphaResidual_differentiableAt t (m * r)).hasDerivAt.comp r
    (hasDerivAt_const_mul m)).const_mul m
  have hBase : DifferentiableAt ℝ (SoftSAFT.alpha t m) r :=
    by
      convert (hRef.fun_add (Chain.alpha_hasDerivAt t m r hg)).differentiableAt using 1
      funext x
      simp only [SoftSAFT.alpha, SoftSAFT.alphaFromParts, Function.comp_apply]
  have hAssoc := Association.alpha_hasDerivAt t m scale r hk
  have hTotal := hBase.hasDerivAt.fun_add hAssoc
  change HasDerivAt (alpha t m scale)
    (deriv (SoftSAFT.alpha t m) r + _) r at hTotal
  unfold pressure
  rw [SoftSAFT.pressure_fromHelmholtz t m r ht hg, Association.pressure_fromHelmholtz t m scale r hk,
    hTotal.deriv, hAssoc.deriv]
  unfold pressureFromResidualSlope
  ring

/-- The Helmholtz density term including the ideal logarithm. -/
@[expose] noncomputable def helmholtz (t m scale r : ℝ) : ℝ :=
  Real.log r + alpha t m scale r

theorem potential_hasDerivAt (t m scale p r : ℝ) (ht : t ≠ 0) (hr : r ≠ 0)
    (hg : 0 < Chain.contact t (m * r)) (hk : 0 ≤ Association.coupling t m scale r) :
    HasDerivAt (Coexistence.potential t (helmholtz t m scale) p)
      ((pressure t m scale r - p) / (t * r ^ 2)) r := by
  have hBase := SoftSAFT.gibbsAtPressure_hasDerivAt t m p r ht hr hg
  have hAssoc := Association.alpha_hasDerivAt t m scale r hk
  convert hBase.fun_add hAssoc using 1
  · funext x
    unfold Coexistence.potential helmholtz alpha SoftSAFT.gibbsAtPressure
    ring
  · unfold pressure Association.pressure Association.pressureFromAlphaSlope
    field_simp [ht, hr]
    ring

/-- Second segment-density derivative of the bonding integral. -/
@[expose] noncomputable def bondingIntegralCurvature (t s : ℝ) : ℝ :=
  SoftSAFT.seriesSlope s 1
    (Chain.differentiatedCoefficients Nat.cast (Association.bondingCoefficients t).tail 0) 0 / 38400

private theorem bondingIntegralSlope_hasDerivAt (t s : ℝ) :
    HasDerivAt (Association.bondingIntegralSlope t) (bondingIntegralCurvature t s) s := by
  convert (SoftSAFT.densitySeries_hasDerivAt s 1
      (Chain.differentiatedCoefficients Nat.cast (Association.bondingCoefficients t).tail 0) 0).div_const 38400 using 1
  · funext x
    simp only [Association.bondingIntegralSlope, Association.integralSlopeFromCoefficients,
      Chain.contactDerivative]
  · rfl

@[expose] noncomputable def couplingCurvature (t m scale r : ℝ) : ℝ :=
  scale * (2 * m * Association.bondingIntegralSlope t (m * r) +
    r * m ^ 2 * bondingIntegralCurvature t (m * r))

private theorem couplingSlope_hasDerivAt (t m scale r : ℝ) :
    HasDerivAt (Association.couplingSlope t m scale) (couplingCurvature t m scale r) r := by
  have hI := (Association.bondingIntegral_hasDerivAt t (m * r)).comp r (hasDerivAt_const_mul m)
  have hI' := (bondingIntegralSlope_hasDerivAt t (m * r)).comp r (hasDerivAt_const_mul m)
  convert (hI.fun_add (((hasDerivAt_id r).mul_const m).fun_mul hI')).const_mul scale using 1
  · funext x
    simp only [Association.couplingSlope, Association.couplingSlopeFromIntegral, Function.comp_apply, id_eq]
  · simp only [couplingCurvature, Function.comp_apply, id_eq, one_mul]
    ring

/-- Explicit association contribution to the density derivative of pressure. -/
@[expose] noncomputable def associationPressureSlope (t r x rad k' k'' : ℝ) : ℝ :=
  -t * (2 * r * x ^ 2 * k' + r ^ 2 * x ^ 2 * k'' - 2 * r ^ 2 * x ^ 3 * k' ^ 2 / rad)

theorem associationPressure_hasDerivAt (t m scale r : ℝ) (hk : 0 ≤ Association.coupling t m scale r) :
    HasDerivAt (Association.pressure t m scale)
      (associationPressureSlope t r
        (Association.siteFraction Real.sqrt (Association.coupling t m scale r))
        (Real.sqrt (1 + 4 * Association.coupling t m scale r))
        (Association.couplingSlope t m scale r) (couplingCurvature t m scale r)) r := by
  have hX := (Association.siteFraction_hasDerivAt hk).comp r (Association.coupling_hasDerivAt t m scale r)
  have hK := couplingSlope_hasDerivAt t m scale r
  convert ((hasDerivAt_pow 2 r).fun_mul ((hX.pow 2).fun_mul hK)).const_mul (-t) using 1
  · funext x
    unfold Association.pressure Association.pressureFromAlphaSlope Association.alphaSlopeFromCoupling
    simp only [Pi.pow_apply, Function.comp_apply]
    ring
  · simp only [associationPressureSlope, Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, div_eq_mul_inv]
    ring

end LeanSAFT.AssociatingSoftSAFT
