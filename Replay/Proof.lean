import Windows
namespace Certified
open LeanSAFT.Coexistence

def tests (a : E) (t : ℚ) (v l p : Window) (v0 l0 v1 l1 : Witness) : List Bool :=
  let P := pressure a t
  [decide (0 < t ∧ p.lo ≤ p.hi ∧ v.hi < l.lo),
   authentic a t v p, authentic a t l p,
   v0.check P v p.lo,l0.check P l p.lo,v1.check P v p.hi,l1.check P l p.hi,
   below (v0.gbox a t p.lo) (l0.gbox a t p.lo),
   below (l1.gbox a t p.hi) (v1.gbox a t p.hi)]

def passes (a : E) (t : ℚ) (v l p : Window) (v0 l0 v1 l1 : Witness) :=
  (tests a t v l p v0 l0 v1 l1).all id

/-- Both windows have a unique increasing-branch inverse at *every* pressure.
Exactly one pressure in the specified bracket realizes coexistence on them. -/
def Result (a : E) (t : ℚ) (v l p : Window) : Prop :=
  let P := (pressure a t).val
  (∀ q ∈ p.set, (∃! r, r ∈ v.set ∧ P r = q) ∧ (∃! r, r ∈ l.set ∧ P r = q)) ∧
  ∃! q, q ∈ p.set ∧ ∃ x ∈ v.set, ∃ y ∈ l.set,
    P x = q ∧ P y = q ∧ potential t a.val q x = potential t a.val q y

theorem sound {a : E} {t : ℚ} {v l p : Window} {v0 l0 v1 l1 : Witness}
    (h : passes a t v l p v0 l0 v1 l1 = true) : Result a t v l p := by
  simp only [passes, tests, List.all_cons, List.all_nil, id_eq,
    Bool.and_eq_true_iff, and_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht,hp,hs⟩,hv,hl,hv0,hl0,hv1,hl1,h0,h1⟩ := h
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hp' : (p.lo:ℝ) ≤ p.hi := by exact_mod_cast hp
  have hs' : (v.hi:ℝ) < l.lo := by exact_mod_cast hs
  obtain ⟨bv,dv⟩ := certify ht' hv
  obtain ⟨bl,dl⟩ := certify ht' hl
  have low : (p.lo:ℝ) ∈ p.set := ⟨le_rfl,hp'⟩
  have high : (p.hi:ℝ) ∈ p.set := ⟨hp',le_rfl⟩
  constructor
  · intro q hq
    obtain ⟨x,hx,ex⟩ := bv.exists_root q hq
    obtain ⟨y,hy,ey⟩ := bl.exists_root q hq
    exact ⟨⟨x,⟨hx,ex⟩,fun _ h => bv.strictMonoOn.injOn h.1 hx (h.2.trans ex.symm)⟩,
      ⟨y,⟨hy,ey⟩,fun _ h => bl.strictMonoOn.injOn h.1 hy (h.2.trans ey.symm)⟩⟩
  · exact existsUnique_coexistence bv bl dv dl ht' hp' hs'
      (below_ok (v0.enclosed bv low hv0) (l0.enclosed bl low hl0) h0).le
      (below_ok (l1.enclosed bl high hl1) (v1.enclosed bv high hv1) h1).le

end Certified
