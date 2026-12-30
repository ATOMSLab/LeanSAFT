import Bridge
import Pole
namespace Certified
open LeanSAFT LeanSAFT.Association

def Tail (a y : E) (d : ℚ) : Prop :=
  (∀ c : ℝ, 0 < c → c ≤ d → 0 < y.val c ∧ y.val c < 1) ∧
  (∀ c : ℝ, (d:ℝ) ≤ c → y.val c < 1 → 10 ≤ a.val c)

theorem lowOk {a : E} {q l u : ℚ} {c : ℝ} (h : checkSign a q true l u = true)
    (hc : c ∈ Set.Icc (l:ℝ) (u:ℝ)) : a.val c < q := sign_ok h hc
theorem highOk {a : E} {q l u : ℚ} {c : ℝ} (h : checkSign a q false l u = true)
    (hc : c ∈ Set.Icc (l:ℝ) (u:ℝ)) : (q:ℝ) < a.val c := sign_ok h hc

theorem tail_ok {m s e T eb k dh kh d : ℚ} (h : topCheck m s e T eb k dh kh d = true) :
    Tail (fluid m s e T eb k dh kh) (eta m s e T dh) d := by
  simp only [topCheck,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true_iff,
    Bool.or_eq_true_iff,and_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hm',he,hT,hd⟩,h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  let a := eta m s e T dh
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm0 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m:ℝ) ≤ 3 := by exact_mod_cast hm'
  have he0 : (0:ℝ) < e := by exact_mod_cast he
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have r0 := below_ok (qmem (19/20)) (E.enclosed (qmem d) E.noneH a) h0
  have r1 := below_ok (E.enclosed (qmem d) E.noneH a) (qmem 1) h1
  have r2 := below_ok (qmem 1) (E.enclosed (qmem 45000) E.noneH a) h2
  norm_num at r0 r1 r2
  have hp : 0 < a.val 1 := by
    have hpos : 0 < a.val d := by linarith
    rw [show a.val d = a.val 1 * (d:ℝ) from linearEta _ _ _ _ _ _] at hpos
    exact pos_of_mul_pos_left hpos (by linarith)
  have incr : StrictMono a.val := by
    intro u v huv
    change (eta m s e T dh).val u < (eta m s e T dh).val v
    rw [linearEta _ _ _ _ _ u,linearEta _ _ _ _ _ v]
    exact mul_lt_mul_of_pos_left huv hp
  constructor
  · intro c hc hu
    exact ⟨by rw [linearEta]; exact mul_pos hp hc, (incr.monotone hu).trans_lt r1⟩
  intro c hc hy
  have hy0 : 19/20 ≤ a.val c := r0.le.trans (incr.monotone hc)
  have hu : c ≤ 45000 := (incr.lt_iff_lt.mp (hy.trans r2)).le
  have hr : c ∈ Set.Icc (d:ℝ) ((45000:ℚ):ℝ) := ⟨hc,by simpa using hu⟩
  have hyi : a.val c ∈ Set.Icc ((19/20:ℚ):ℝ) ((1:ℚ):ℝ) :=
    ⟨by norm_num; exact hy0,by simpa using hy.le⟩
  have hb := highOk h3 hr
  have hb' := lowOk h4 hr
  have hi := lowOk h5 hyi
  have hj := lowOk h6 hyi
  norm_num only [Rat.cast_zero,Rat.cast_ofNat] at hb hb' hi hj
  rw [decompose]
  refine le_add_of_nonneg_of_le (Real.log_nonneg (hd'.trans hc)) ?_
  refine pole hm0 hm1 hy0 hy hb.le hb'.le (div_pos he0 hT0).le hi.le hj.le ?_
  rcases h7 with hk | ⟨hlo,hhi⟩
  · left
    simp only [assE, hk, ↓reduceIte]
    exact Rat.cast_zero
  · right
    have hk0 := highOk hlo hr
    have hk1 := lowOk hhi hr
    norm_num only [Rat.cast_zero,Rat.cast_ofNat] at hk0 hk1
    by_cases hk : k = 0
    · have hz : (strength s eb T k kh).val c = 0 := by
        simp [strength,hk,vm,vq]
      exact False.elim (hk0.ne' hz)
    refine ⟨_,hk0.le,hk1.le,?_⟩
    simp only [assE,hk,↓reduceIte,va,vm,vs,vl,vr,vd,v1,v2,v4,vg,siteFraction]
end Certified
