import Sides
import Tail
namespace Certified
open LeanSAFT.Coexistence

def Stable (a eta : E) (t : ℚ) (v l p : Window) : Prop :=
  let P := (pressure a t).val
  ∃! q, q ∈ p.set ∧ ∃ x ∈ v.set, ∃ y ∈ l.set,
    0 < x ∧ x < y ∧ (0 < eta.val x ∧ eta.val x < 1) ∧ (0 < eta.val y ∧ eta.val y < 1) ∧
    P x = q ∧ P y = q ∧ potential t a.val q x = potential t a.val q y ∧
    ∀ c : ℝ, 0 < c → eta.val c < 1 →
      potential t a.val q x ≤ potential t a.val q c ∧ potential t a.val q y ≤ potential t a.val q c

theorem stability {r y : E} {t cap d : ℚ} {v l p : Window} {b l0 v1 l1 mid : Witness}
    (h : passes (full r) t v l p b l0 v1 l1 = true)
    (bounds : 0 < p.lo ∧ v.hi ≤ mid.w.lo ∧ mid.w.lo ≤ mid.w.hi ∧ mid.w.hi ≤ l.lo ∧
      l.hi ≤ d ∧ b.w.lo ≤ b.w.hi ∧ v.lo ≤ b.w.lo ∧ b.w.lo ≤ v.hi ∧ cap ≤ 10)
    (ub : below (b.gbox (full r) t p.hi) (Q cap) = true)
    (lb : below (Q cap) (mid.gbox (full r) t p.lo) = true)
    (hd : splitCheck (ready r) 15 0 d = true)
    (hA : checkSign (reducedP r t) p.lo true 0 v.lo = true)
    (hB : checkSign (reducedP r t) p.hi false v.hi mid.w.lo = true)
    (hC : checkSign (reducedP r t) p.lo true mid.w.hi l.lo = true)
    (hD : checkSign (reducedP r t) p.hi false l.hi d = true)
    (tail : Tail (full r) y d) : Stable (full r) y t v l p := by
  obtain ⟨q,⟨hq,x,hx,z,hz,px,pz,eq⟩,uniq⟩ := (sound h).2
  simp only [passes,tests,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true_iff,
    and_true,decide_eq_true_eq] at h
  obtain ⟨⟨ht,_,hs⟩,hv,hl,_⟩ := h
  obtain ⟨hp,hvhi,hm,hlLo,hld,hw,hw1,hw2,hcap⟩ := bounds
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hq0 : 0 < q := lt_of_lt_of_le (by exact_mod_cast hp) hq.1
  obtain ⟨bv,_⟩ := certify ht' hv
  obtain ⟨bl,_⟩ := certify ht' hl
  have hv' : (v.hi:ℝ) ≤ mid.w.lo := by exact_mod_cast hvhi
  have hm' : (mid.w.lo:ℝ) ≤ mid.w.hi := by exact_mod_cast hm
  have hl' : (mid.w.hi:ℝ) ≤ l.lo := by exact_mod_cast hlLo
  have hld' : (l.hi:ℝ) ≤ d := by exact_mod_cast hld
  have hmD := hm'.trans (hl'.trans (bl.ordered.trans hld'))
  have hx0 := bv.density_pos.trans_le hx.1
  have hz0 := bl.density_pos.trans_le hz.1
  have hsep : (v.hi:ℝ) < l.lo := by exact_mod_cast hs
  refine ⟨q,⟨hq,x,hx,z,hz,hx0,lt_of_le_of_lt hx.2 (hsep.trans_le hz.1),
    tail.1 x hx0 (hx.2.trans (hv'.trans hmD)),tail.1 z hz0 (hz.2.trans hld'),px,pz,eq,?_⟩,?_⟩
  · have rate := gRate ht' hd q
    have left (c : ℝ) (hc : 0 < c) (hu : c ≤ mid.w.lo) :
        potential t (full r).val q x ≤ potential t (full r).val q c := by
      refine sideMin bv ht' hq hx px (l:=0) bv.density_pos.le hv' ?_ ?_
        (fun u hu' hud => rate u hu' (hud.trans hmD)) hc hc.le hu
      · intro u hu' _ huv
        rw [pressure_eq _ _ hu']
        exact lowOk hA ⟨by simpa using hu'.le,huv⟩
      · intro u hu' huv hum
        rw [pressure_eq _ _ hu']
        exact highOk hB ⟨huv,hum⟩
    have hbw : (b.w.lo:ℝ) ∈ b.w.set := ⟨le_rfl,by exact_mod_cast hw⟩
    have hbv : (b.w.lo:ℝ) ∈ v.set := ⟨by exact_mod_cast hw1,by exact_mod_cast hw2⟩
    have hb0 := bv.density_pos.trans_le hbv.1
    have best : potential t (full r).val q x < cap := by
      refine (left _ hb0 (hbv.2.trans hv')).trans_lt (lt_of_le_of_lt ?_
        (below_ok (boxG b (full r) t p.hi hbw) (qmem cap) ub))
      exact add_le_add_right (div_le_div_of_nonneg_right hq.2 (mul_pos ht' hb0).le) _
    intro c hc hy
    rw [← eq, and_self]
    rcases le_total c (mid.w.lo:ℝ) with h1 | h1
    · exact left c hc h1
    rcases le_total c (mid.w.hi:ℝ) with h2 | h2
    · refine best.le.trans ((below_ok (qmem cap)
        (boxG mid (full r) t p.lo ⟨h1,h2⟩) lb).le.trans ?_)
      exact add_le_add_right (div_le_div_of_nonneg_right hq.1 (mul_pos ht' hc).le) _
    rcases le_total c (d:ℝ) with h3 | h3
    · rw [eq]
      refine sideMin bl ht' hq hz pz hl' hld' ?_ ?_ rate hc h2 h3
      · intro u hu hul huu
        rw [pressure_eq _ _ hu]
        exact lowOk hC ⟨hul,huu⟩
      · intro u hu hul huu
        rw [pressure_eq _ _ hu]
        exact highOk hD ⟨hul,huu⟩
    · have hc10 : (cap:ℝ) ≤ 10 := by exact_mod_cast hcap
      exact best.le.trans (hc10.trans (le_add_of_le_of_nonneg (tail.2 c h3 hy)
        (div_pos hq0 (mul_pos ht' hc)).le))
  · rintro q' ⟨hq',x',hx',z',hz',_,_,_,_,px',pz',eq',_⟩
    exact uniq q' ⟨hq',x',hx',z',hz',px',pz',eq'⟩
#print axioms stability
end Certified
