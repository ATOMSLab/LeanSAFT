import PCBounds
import LeanSAFT.Association
namespace Certified
open LeanSAFT LeanSAFT.Association

/- Bounds at the open packing pole. With w = 1/(1-η), the sphere
term grows quadratically. Linear log bounds suffice on w ≥ 20. -/
theorem siteBound {w k : ℝ} (hw : 20 ≤ w) (hk : 0 ≤ k) (hu : k ≤ 150*w^3) :
    let X := siteFraction Real.sqrt k
    (-30:ℝ)-6*w ≤ 2*Real.log X-X+1 := by
  let X := siteFraction Real.sqrt k
  obtain ⟨hx,h1,he⟩ := siteFraction_spec hk
  change X + k*X^2 = 1 at he
  change 0 < X at hx
  change X ≤ 1 at h1
  have hw0 : 0 < w := by linarith
  have h3 := one_le_pow₀ (show 1 ≤ w by linarith) (n := 3)
  have ha : 1 ≤ (1+k)*X := by nlinarith [mul_le_mul_of_nonneg_left (show X^2 ≤ X by nlinarith) hk]
  have hb : 1/X ≤ (6*w)^3 := by
    apply (div_le_iff₀ hx).mpr
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have hc := Real.log_le_log (by positivity) hb
  rw [one_div,Real.log_inv,Real.log_pow, Real.log_mul (by norm_num) hw0.ne'] at hc
  norm_num at hc
  change -30-6*w ≤ 2*Real.log X-X+1
  linarith [Real.log_le_sub_one_of_pos hw0,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]

theorem pole {m y B e i j assoc : ℝ}
    (hm : 2 ≤ m) (hm' : m ≤ 3) (hy : 19/20 ≤ y) (hy' : y < 1)
    (hb : 0 ≤ B) (hb' : B ≤ 18) (he : 0 ≤ e) (hi : i ≤ 12) (hj : j ≤ 0)
    (hassoc : assoc = 0 ∨ ∃ k : ℝ, 0 ≤ k ∧ k ≤ 150 ∧
      let X := siteFraction Real.sqrt (k * PC.contact y)
      assoc = 2*Real.log X-X+1) :
    10 ≤ PC.hard Real.log m y + -(B*(2*i+m*PC.correction m y*e*j)) + assoc := by
  let w := 1/(1-y)
  have hu : 0 < 1-y := by linarith
  have hw : 20 ≤ w := (le_div_iff₀ hu).mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hg : 0 < PC.contact y := div_pos (by linarith) (pow_pos hu 3)
  have hg' : PC.contact y ≤ w^3 := by
    unfold w PC.contact
    rw [div_pow,one_pow]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlog := Real.log_le_log hg hg'
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hchain : -6*w ≤ PC.chain Real.log m y := by
    have h : Real.log (PC.contact y) ≤ 3*w := by linarith [Real.log_le_sub_one_of_pos hw0]
    unfold PC.chain
    nlinarith [mul_le_mul_of_nonpos_left h (show 1-m ≤ 0 by linarith)]
  have hhs : 2*w^2 ≤ PC.spheres m y := by
    unfold PC.spheres w
    rw [div_pow,one_pow]
    exact mul_le_mul hm (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
      (by positivity) (by linarith)
  have has : -30-6*w ≤ assoc := by
    rcases hassoc with h | ⟨k,hk,hk',h⟩
    · linarith
    · rw [h]
      exact siteBound hw (mul_nonneg hk hg.le) (mul_le_mul hk' hg' hg.le (by norm_num))
  have hc := (PC.correction_bounds (show 1 ≤ m by linarith) (show 0 ≤ y by linarith) hy').1
  have hm0 : 0 ≤ m := by linarith
  have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m*PC.correction m y*e by positivity) hj
  have hd : B*(2*i+m*PC.correction m y*e*j) ≤ 18*24 :=
    mul_le_mul_of_nonneg_left (by linarith : 2*i+m*PC.correction m y*e*j ≤ 24) hb |>.trans
      (mul_le_mul_of_nonneg_right hb' (by norm_num))
  unfold PC.hard
  nlinarith [sq_nonneg (w-20)]
end Certified
