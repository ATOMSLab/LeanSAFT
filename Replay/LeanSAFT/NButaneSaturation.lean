module

public import LeanSAFT.Saturation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.SoftSAFT.NButane.saturation

open BracketChecker

local notation "P" => pressure (1.3225 : ℝ) 2.134
local notation "pLow" => (0.0069063 : ℝ)
local notation "pHigh" => (0.0069064 : ℝ)

private theorem sqrt_bounds : Real.sqrt 1.3225 ∈ Set.Icc 1.149999999999999 1.150000000000001 :=
  sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem sqrt_exact : Real.sqrt 1.3225 = 1.15 := by
  have h : Real.sqrt 1.3225 ∈ Set.Icc 1.15 1.15 :=
    sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_antisymm h.2 h.1

private theorem pressure_crossing {p lo hi : ℝ}
    (h : BracketCertificate 1.3225 2.134 p lo hi) : P lo ≤ p ∧ p ≤ P hi := by
  have hgLo := h.contact lo ⟨le_rfl, h.ordered⟩
  have hgHi := h.contact hi ⟨h.ordered, le_rfl⟩
  have hLo := h.lower
  have hHi := h.upper
  rw [bracketResidual_eq _ _ _ _ hgLo] at hLo
  rw [bracketResidual_eq _ _ _ _ hgHi] at hHi
  exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left hLo hgLo),
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hHi hgHi)⟩

private theorem log8_bounds : Real.log 8 ∈ Set.Icc 2.0794415416 2.0794415418 := by
  check_log_interval from (show (8 : ℝ) ∈ Set.Icc 8 8 by norm_num [Set.mem_Icc])

-- Scale the dilute densities into the log checker's Taylor range.
private theorem log_scale {r : ℝ} (hr : 0 < r) :
    Real.log r = Real.log (8 * r) - Real.log 8 := by
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hr.ne']
  ring

namespace vaporLow

private theorem damping_lo :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.005738312570) ^ 2)) ∈
      Set.Icc 0.999550240024895234 0.999550240024895834 := by
  check_damping

private theorem damping_hi :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.005738312573) ^ 2)) ∈
      Set.Icc 0.999550240024425069 0.999550240024425669 := by
  check_damping

private theorem bracket : BracketCertificate 1.3225 2.134 pLow 0.005738312570 0.005738312573 := by
  check_density_bracket using sqrt_bounds, damping_lo, damping_hi

private theorem gibbs_bounds {r : ℝ} (hr : r ∈ Set.Icc (0.005738312570 : ℝ) 0.005738312573) :
    gibbsAtPressure 1.3225 2.134 pLow r ∈ Set.Icc (-4.3413984) (-4.3413978) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.005738312570).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-5.16059011) (-5.16059007) := by
    have hArg : 8 * r ∈ Set.Icc (8 * 0.005738312570) (8 * 0.005738312573) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (8 * r) ∈ Set.Icc (-3.08114856) (-3.08114853) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log8_bounds.2],
      by linarith only [hScaled.2, log8_bounds.1]⟩
  have hContact : Chain.contact 1.3225 (2.134 * r) ∈ Set.Icc 1.006667325 1.006667328 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact 1.3225 (2.134 * r)) ∈ Set.Icc 0.00664518 0.00664521 := by
    check_log_interval from hContact
  have hDamp := damping_mem_on (by norm_num) (by norm_num) hr damping_lo damping_hi
  have hAlpha : alpha 1.3225 2.134 r ∈ Set.Icc (-0.0908588) (-0.0908585) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hPV : pLow / (1.3225 * r) ∈ Set.Icc 0.91005062 0.91005065 := by
    have hDen : 0 < (1.3225 : ℝ) * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold gibbsAtPressure
  exact ⟨by linarith only [hLog.1, hAlpha.1, hPV.1], by linarith only [hLog.2, hAlpha.2, hPV.2]⟩

end vaporLow

namespace vaporHigh

private theorem damping_lo :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.005738404573) ^ 2)) ∈
      Set.Icc 0.999550225605920643 0.999550225605921243 := by
  check_damping

private theorem damping_hi :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.005738404576) ^ 2)) ∈
      Set.Icc 0.999550225605450470 0.999550225605451070 := by
  check_damping

private theorem bracket : BracketCertificate 1.3225 2.134 pHigh 0.005738404573 0.005738404576 := by
  check_density_bracket using sqrt_bounds, damping_lo, damping_hi

private theorem gibbs_bounds {r : ℝ} (hr : r ∈ Set.Icc (0.005738404573 : ℝ) 0.005738404576) :
    gibbsAtPressure 1.3225 2.134 pHigh r ∈ Set.Icc (-4.3413852) (-4.3413846) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.005738404573).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-5.16057408) (-5.16057404) := by
    have hArg : 8 * r ∈ Set.Icc (8 * 0.005738404573) (8 * 0.005738404576) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (8 * r) ∈ Set.Icc (-3.08113253) (-3.08113250) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log8_bounds.2],
      by linarith only [hScaled.2, log8_bounds.1]⟩
  have hContact : Chain.contact 1.3225 (2.134 * r) ∈ Set.Icc 1.006667428 1.006667431 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact 1.3225 (2.134 * r)) ∈ Set.Icc 0.00664529 0.00664532 := by
    check_log_interval from hContact
  have hDamp := damping_mem_on (by norm_num) (by norm_num) hr damping_lo damping_hi
  have hAlpha : alpha 1.3225 2.134 r ∈ Set.Icc (-0.0908602) (-0.0908599) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hPV : pHigh / (1.3225 * r) ∈ Set.Icc 0.91004921 0.91004924 := by
    have hDen : 0 < (1.3225 : ℝ) * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold gibbsAtPressure
  exact ⟨by linarith only [hLog.1, hAlpha.1, hPV.1], by linarith only [hLog.2, hAlpha.2, hPV.2]⟩

end vaporHigh

namespace liquidLow

private theorem damping_lo :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.331504237813) ^ 2)) ∈
      Set.Icc 0.222824280199778014 0.222824280199778614 := by
  check_damping

private theorem damping_hi :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.331504237816) ^ 2)) ∈
      Set.Icc 0.222824280193723031 0.222824280193723631 := by
  check_damping

private theorem bracket : BracketCertificate 1.3225 2.134 pLow 0.331504237813 0.331504237816 := by
  check_density_bracket using sqrt_bounds, damping_lo, damping_hi

private theorem gibbs_bounds {r : ℝ} (hr : r ∈ Set.Icc (0.331504237813 : ℝ) 0.331504237816) :
    gibbsAtPressure 1.3225 2.134 pLow r ∈ Set.Icc (-4.3413928) (-4.3413923) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.331504237813).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-1.10411470) (-1.10411467) := by
    check_log_interval from hr
  have hContact : Chain.contact 1.3225 (2.134 * r) ∈ Set.Icc 1.432985418 1.432985421 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact 1.3225 (2.134 * r)) ∈ Set.Icc 0.35975996 0.35975999 := by
    check_log_interval from hContact
  have hDamp := damping_mem_on (by norm_num) (by norm_num) hr damping_lo damping_hi
  have hAlpha : alpha 1.3225 2.134 r ∈ Set.Icc (-3.2530309) (-3.2530306) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hPV : pLow / (1.3225 * r) ∈ Set.Icc 0.01575289 0.01575292 := by
    have hDen : 0 < (1.3225 : ℝ) * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold gibbsAtPressure
  exact ⟨by linarith only [hLog.1, hAlpha.1, hPV.1], by linarith only [hLog.2, hAlpha.2, hPV.2]⟩

end liquidLow

namespace liquidHigh

private theorem damping_lo :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.331504245045) ^ 2)) ∈
      Set.Icc 0.222824265603232513 0.222824265603233113 := by
  check_damping

private theorem damping_hi :
    Real.exp (-(3 * ((2.134 : ℝ) * 0.331504245048) ^ 2)) ∈
      Set.Icc 0.222824265597177530 0.222824265597178130 := by
  check_damping

private theorem bracket : BracketCertificate 1.3225 2.134 pHigh 0.331504245045 0.331504245048 := by
  check_density_bracket using sqrt_bounds, damping_lo, damping_hi

private theorem gibbs_bounds {r : ℝ} (hr : r ∈ Set.Icc (0.331504245045 : ℝ) 0.331504245048) :
    gibbsAtPressure 1.3225 2.134 pHigh r ∈ Set.Icc (-4.3413927) (-4.3413921) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.331504245045).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-1.10411468) (-1.10411465) := by
    check_log_interval from hr
  have hContact : Chain.contact 1.3225 (2.134 * r) ∈ Set.Icc 1.432985457 1.432985460 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact 1.3225 (2.134 * r)) ∈ Set.Icc 0.35975999 0.35976002 := by
    check_log_interval from hContact
  have hDamp := damping_mem_on (by norm_num) (by norm_num) hr damping_lo damping_hi
  have hAlpha : alpha 1.3225 2.134 r ∈ Set.Icc (-3.2530310) (-3.2530307) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hPV : pHigh / (1.3225 * r) ∈ Set.Icc 0.01575312 0.01575315 := by
    have hDen : 0 < (1.3225 : ℝ) * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold gibbsAtPressure
  exact ⟨by linarith only [hLog.1, hAlpha.1, hPV.1], by linarith only [hLog.2, hAlpha.2, hPV.2]⟩

end liquidHigh

theorem vapor_branch : PressureBranch 1.3225 2.134 pLow pHigh 0.005738312570 0.005738404576 := by
  have hContact (r : ℝ) (hr : r ∈ Set.Icc (0.005738312570 : ℝ) 0.005738404576) :
      0 < Chain.contact 1.3225 (2.134 * r) := by
    check_eos_interval
  have hSlope : ∀ r ∈ Set.Icc (0.005738312570 : ℝ) 0.005738404576, 0 < bracketSlope 1.3225 2.134 r := by
    check_density_slope using sqrt_bounds, vaporLow.damping_lo, vaporHigh.damping_hi
  exact ⟨by norm_num, by norm_num, hContact,
    fun r hr => (bracketSlope_pos_iff (hContact r hr)).mp (hSlope r hr),
    (pressure_crossing vaporLow.bracket).1, (pressure_crossing vaporHigh.bracket).2⟩

theorem liquid_branch : PressureBranch 1.3225 2.134 pLow pHigh 0.331504237813 0.331504245048 := by
  have hContact (r : ℝ) (hr : r ∈ Set.Icc (0.331504237813 : ℝ) 0.331504245048) :
      0 < Chain.contact 1.3225 (2.134 * r) := by
    check_eos_interval
  have hSlope : ∀ r ∈ Set.Icc (0.331504237813 : ℝ) 0.331504245048, 0 < bracketSlope 1.3225 2.134 r := by
    check_density_slope using sqrt_bounds, liquidLow.damping_lo, liquidHigh.damping_hi
  exact ⟨by norm_num, by norm_num, hContact,
    fun r hr => (bracketSlope_pos_iff (hContact r hr)).mp (hSlope r hr),
    (pressure_crossing liquidLow.bracket).1, (pressure_crossing liquidHigh.bracket).2⟩

/-- Certified vapor-minus-liquid Gibbs gap at the lower pressure endpoint. -/
theorem gibbs_gap_low :
    vapor_branch.gibbs pLow - liquid_branch.gibbs pLow ∈ Set.Icc (-0.0000061) (-0.0000050) := by
  obtain ⟨v, hv, hvP⟩ := vaporLow.bracket.exists_root
  obtain ⟨l, hl, hlP⟩ := liquidLow.bracket.exists_root
  have hp : pLow ∈ Set.Icc pLow pHigh := by norm_num [Set.mem_Icc]
  rw [vapor_branch.gibbs_eq_of_root hp ⟨hv.1, hv.2.trans (by norm_num)⟩ hvP,
    liquid_branch.gibbs_eq_of_root hp ⟨hl.1, hl.2.trans (by norm_num)⟩ hlP]
  have hV := vaporLow.gibbs_bounds hv
  have hL := liquidLow.gibbs_bounds hl
  exact ⟨by linarith only [hV.1, hL.2], by linarith only [hV.2, hL.1]⟩

/-- Certified vapor-minus-liquid Gibbs gap at the upper pressure endpoint. -/
theorem gibbs_gap_high :
    vapor_branch.gibbs pHigh - liquid_branch.gibbs pHigh ∈ Set.Icc (0.0000069) (0.0000081) := by
  obtain ⟨v, hv, hvP⟩ := vaporHigh.bracket.exists_root
  obtain ⟨l, hl, hlP⟩ := liquidHigh.bracket.exists_root
  have hp : pHigh ∈ Set.Icc pLow pHigh := by norm_num [Set.mem_Icc]
  rw [vapor_branch.gibbs_eq_of_root hp ⟨(by norm_num : (0.005738312570 : ℝ) ≤ 0.005738404573).trans hv.1, hv.2⟩ hvP,
    liquid_branch.gibbs_eq_of_root hp ⟨(by norm_num : (0.331504237813 : ℝ) ≤ 0.331504245045).trans hl.1, hl.2⟩ hlP]
  have hV := vaporHigh.gibbs_bounds hv
  have hL := liquidHigh.gibbs_bounds hl
  exact ⟨by linarith only [hV.1, hL.2], by linarith only [hV.2, hL.1]⟩

/-- A uniform Gibbs lower bound for the vapor branch over the coexistence pressure bracket. -/
theorem vapor_gibbs_lower {p : ℝ} (hp : p ∈ Set.Icc pLow pHigh) :
    (-4.4 : ℝ) < vapor_branch.gibbs p := by
  have hpLow : pLow ∈ Set.Icc pLow pHigh := by norm_num [Set.mem_Icc]
  obtain ⟨v, hv, hvP⟩ := vaporLow.bracket.exists_root
  have hLow := (vaporLow.gibbs_bounds hv).1
  have hEq := vapor_branch.gibbs_eq_of_root hpLow ⟨hv.1, hv.2.trans (by norm_num)⟩ hvP
  have hPos := vapor_branch.density_pos.trans_le (vapor_branch.density_spec hp).1.1
  have hIncrease := (div_nonneg (sub_nonneg.mpr hp.1)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.3225) hPos.le)).trans
    (vapor_branch.gibbs_change_bounds (by norm_num) hpLow hp).1
  linarith only [hLow, hEq, hIncrease]

/-- Unique pressure of equal Gibbs energies on the certified n-butane branches. -/
theorem saturation_pressure :
    ∃! p, p ∈ Set.Icc pLow pHigh ∧
      ∃ v ∈ Set.Icc (0.005738312570 : ℝ) 0.005738404576,
        ∃ l ∈ Set.Icc (0.331504237813 : ℝ) 0.331504245048,
          P v = p ∧ P l = p ∧ gibbsAtPressure 1.3225 2.134 p v = gibbsAtPressure 1.3225 2.134 p l := by
  apply existsUnique_coexistence vapor_branch liquid_branch (by norm_num) (by norm_num) (by norm_num)
  · exact sub_nonpos.mp (gibbs_gap_low.2.trans (by norm_num))
  · exact sub_nonneg.mp ((by norm_num : (0 : ℝ) ≤ 0.0000069).trans gibbs_gap_high.1)

end LeanSAFT.SoftSAFT.NButane.saturation
