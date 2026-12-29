module

public import LeanSAFT.Pure.VRMie
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local checks for pure SAFT-VR Mie

These cover the prefactor, the conversion of a diameter enclosure to
packing fraction, and the hard-sphere factor used in the second-order
dispersion and chain terms. The diameter bounds are hypotheses.
-/

public section

namespace LeanSAFT.Pure.Mie

theorem prefactor_pos {lr la : ℝ} (ha : 0 < la) (hr : la < lr) :
    0 < prefactor lr la := by
  have hd := sub_pos.mpr hr
  have hp := ha.trans hr
  exact mul_pos (div_pos hp hd) (Real.rpow_pos_of_pos (div_pos hp ha) _)

theorem lj_prefactor : prefactor (12 : ℝ) 6 = 4 := by
  norm_num [prefactor]

theorem packing_enclosure {m c lo d hi : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hl : 0 ≤ lo) (hlo : lo ≤ d) (hhi : d ≤ hi) :
    PC.packing Real.pi m (c * numberScale) lo ≤ PC.packing Real.pi m (c * numberScale) d ∧
    PC.packing Real.pi m (c * numberScale) d ≤ PC.packing Real.pi m (c * numberScale) hi := by
  have hs : (0 : ℝ) < numberScale := by norm_num [numberScale]
  have hd := hl.trans hlo
  unfold PC.packing
  constructor <;> gcongr

theorem denominator_pos {z : ℝ} (hl : 0 ≤ z) (hu : z < 1) : 0 < hsDen z := by
  have ht := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hu.le)
  unfold hsDen
  nlinarith [sq_nonneg (z ^ 2)]

/-- Analytic packing derivative used inside the Mie chain correction. -/
theorem hsFactor_hasDerivAt {z : ℝ} (hl : 0 ≤ z) (hu : z < 1) :
    HasDerivAt hsFactor (hsSlope z) z := by
  have hn := denominator_pos hl hu
  have h := hasDerivAt_id' z
  have hd := ((((h.fun_add (h.pow 2)).fun_sub (h.pow 3)).const_mul 4).fun_add
    (h.pow 4)).add_const 1
  have hnumer := (h.const_sub 1).pow 4
  convert hnumer.div hd hn.ne' using 1
  · rfl
  · unfold hsSlope hsDen
    norm_num
    ring

end LeanSAFT.Pure.Mie
