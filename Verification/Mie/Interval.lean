import Verification.Mie.Diameter
import LeanSAFT.Pure.MieTheory
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signed, outward-rounded intervals for the Mie residual

All endpoints and acceptance tests use rationals. A floating-point log
proposal from the diameter checker is accepted only after verification.
-/
namespace MieCheck

structure I where
  lo : ℚ
  hi : ℚ
  deriving Repr

namespace I
def Mem (a : I) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ a.hi
def pt (q : ℚ) : I := ⟨q,q⟩
def pi : I := ⟨3.14159265358979323846, 3.14159265358979323847⟩
def dn (x : ℚ) := Tight.decode (Tight.down x)
def rounded (a b : ℚ) : I := ⟨dn a,-dn (-b)⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def mul (a b : I) : I :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  rounded (min (min p q) (min r s)) (max (max p q) (max r s))
def inv (a : I) := rounded a.hi⁻¹ a.lo⁻¹
def nz (a : I) := decide (0 < a.lo ∨ a.hi < 0)
/-- Preserve a positive rational lower bound for very small contact
exponentials. The fixed-point floor may vanish before inversion. -/
def expLower (q : ℚ) : ℚ :=
  if q < -60 then (max 0 (Tight.el (q/8)))^8 else Tight.el q

theorem expLower_ok (q : ℚ) : (expLower q:ℝ) ≤ Real.exp q := by
  unfold expLower
  split
  · rw [Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
    have h := max_le (Real.exp_pos _).le (Tight.el_ok (q/8))
    have e := pow_le_pow_left₀ (le_max_left _ _) h 8
    rw [← Real.exp_nat_mul] at e
    norm_num at e
    convert e using 2
    ring
  · exact Tight.el_ok q

def ex (a : I) : I :=
  let b := rounded (expLower a.lo) (expLower (-a.hi))⁻¹
  ⟨expLower a.lo,b.hi⟩
def exOK (a : I) := decide (0 < expLower (-a.hi))

/-- A numerical proposal only. The following test verifies both endpoints. -/
def guess (q : ℚ) : ℚ :=
  let x := (⌊q*100000000000000⌋.toNat.toUInt64.toFloat / 1.0e14).log
  ((x*1.0e14).toUInt64.toNat : ℚ)/100000000000000

def lg (q : ℚ) : Tight.B :=
  let t := guess q
  let tol := if 10 < t then 1/500000000000 else 1/5000000000000
  let a := max 0 (t - tol)
  let b := t + tol
  ⟨a,b,decide (0 < q ∧ 1 ≤ q * Tight.el (-a) ∧ q ≤ Tight.el b)⟩

theorem log_ok (q : ℚ) : (lg q).C (Real.log q) := by
  let a := (lg q).lo
  let b := (lg q).hi
  intro h
  have hh : 0 < q ∧ 1 ≤ q * Tight.el (-a) ∧ q ≤ Tight.el b := of_decide_eq_true h
  have hp : (0:ℝ) < q := by exact_mod_cast hh.1
  have hu : (q:ℝ) ≤ Tight.el b := by exact_mod_cast hh.2.2
  have hl : (1:ℝ) ≤ (q:ℝ) * (Tight.el (-a):ℝ) := by exact_mod_cast hh.2.1
  constructor
  · have ht := hl.trans (mul_le_mul_of_nonneg_left (Tight.el_ok _) hp.le)
    rw [Rat.cast_neg,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at ht
    exact (Real.le_log_iff_exp_le hp).mpr ht
  · exact (Real.log_le_iff_le_exp hp).mpr (hu.trans (Tight.el_ok b))

/-- Reflect small positive arguments so the log proposal is nonnegative. -/
def logPt (q : ℚ) : Tight.B :=
  if q < 1 then
    let r := lg q⁻¹
    ⟨-r.hi, -r.lo, r.ok⟩
  else lg q
def ln (a : I) : I := ⟨(logPt a.lo).lo, (logPt a.hi).hi⟩
def lnOK (a : I) := decide (0 < a.lo) && (logPt a.lo).ok && (logPt a.hi).ok

variable {a b : I} {x y : ℝ}
theorem mem_pt (q : ℚ) : (pt q).Mem q := ⟨le_rfl,le_rfl⟩
theorem mem_pi : pi.Mem Real.pi := by
  have h := And.intro Real.pi_gt_d20.le Real.pi_lt_d20.le
  norm_num [Mem, pi] at h ⊢
  exact h

theorem mem_round {l h : ℚ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) : (rounded l h).Mem x := by
  refine ⟨(Tight.down_le _).trans hl, hh.trans ?_⟩
  change (h:ℝ) ≤ ((-dn (-h) : ℚ):ℝ)
  rw [Rat.cast_neg, le_neg]
  simpa only [dn,Rat.cast_neg] using Tight.down_le (-h)

theorem Mem.add (hx : a.Mem x) (hy : b.Mem y) : (a.add b).Mem (x+y) := by
  simp only [Mem, I.add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Mem.neg (hx : a.Mem x) : a.neg.Mem (-x) := by
  simp only [Mem, I.neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private theorem above {l h t k p : ℝ} (ht : l ≤ t) (hu : t ≤ h)
    (hl : p ≤ l*k) (hh : p ≤ h*k) : p ≤ t*k := by
  rcases le_total 0 k with hk|hk
  · exact hl.trans (mul_le_mul_of_nonneg_right ht hk)
  · exact hh.trans (mul_le_mul_of_nonpos_right hu hk)

private theorem below {l h t k p : ℝ} (ht : l ≤ t) (hu : t ≤ h)
    (hl : l*k ≤ p) (hh : h*k ≤ p) : t*k ≤ p := by
  rcases le_total 0 k with hk|hk
  · exact (mul_le_mul_of_nonneg_right hu hk).trans hh
  · exact (mul_le_mul_of_nonpos_right ht hk).trans hl

theorem Mem.mul (hx : a.Mem x) (hy : b.Mem y) : (a.mul b).Mem (x*y) := by
  apply mem_round <;> simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  · apply above hx.1 hx.2
    · rw [mul_comm _ y]
      apply above hy.1 hy.2 <;> rw [mul_comm _ (a.lo:ℝ)] <;> exact (min_le_left _ _).trans (by
        first | exact min_le_left _ _ | exact min_le_right _ _)
    · rw [mul_comm _ y]
      apply above hy.1 hy.2 <;> rw [mul_comm _ (a.hi:ℝ)] <;> exact (min_le_right _ _).trans (by
        first | exact min_le_left _ _ | exact min_le_right _ _)
  · apply below hx.1 hx.2
    · rw [mul_comm _ y]
      apply below hy.1 hy.2 <;> rw [mul_comm _ (a.lo:ℝ)] <;> apply le_trans _ (le_max_left _ _) <;>
        first | exact le_max_left _ _ | exact le_max_right _ _
    · rw [mul_comm _ y]
      apply below hy.1 hy.2 <;> rw [mul_comm _ (a.hi:ℝ)] <;> apply le_trans _ (le_max_right _ _) <;>
        first | exact le_max_left _ _ | exact le_max_right _ _

theorem Mem.inv (hx : a.Mem x) (ok : a.nz) : a.inv.Mem x⁻¹ ∧ x ≠ 0 := by
  have h : 0 < a.lo ∨ a.hi < 0 := of_decide_eq_true ok
  rcases h with h|h
  · have hl : 0 < (a.lo:ℝ) := by exact_mod_cast h
    have hp := hl.trans_le hx.1
    refine ⟨mem_round ?_ ?_,hp.ne'⟩ <;> rw [Rat.cast_inv]
    · exact inv_anti₀ hp hx.2
    · exact inv_anti₀ hl hx.1
  · have hh : (a.hi:ℝ) < 0 := by exact_mod_cast h
    have hn := hx.2.trans_lt hh
    refine ⟨mem_round ?_ ?_,hn.ne⟩ <;> rw [Rat.cast_inv]
    · simpa using inv_anti₀ (neg_pos.mpr hh) (neg_le_neg hx.2)
    · simpa using inv_anti₀ (neg_pos.mpr hn) (neg_le_neg hx.1)

theorem Mem.ex (hx : a.Mem x) (ok : a.exOK) : a.ex.Mem (Real.exp x) := by
  have lower := (expLower_ok a.lo).trans (Real.exp_le_exp.mpr hx.1)
  refine ⟨lower,(mem_round (h := (expLower (-a.hi))⁻¹) lower ?_).2⟩
  · have h : 0 < expLower (-a.hi) := of_decide_eq_true ok
    have hp : 0 < (expLower (-a.hi):ℝ) := by exact_mod_cast h
    have he := expLower_ok (-a.hi)
    rw [Rat.cast_neg, Real.exp_neg] at he
    rw [Rat.cast_inv]
    exact (Real.exp_le_exp.mpr hx.2).trans (by simpa using inv_anti₀ hp he)

theorem logPt_ok (q : ℚ) : (logPt q).C (Real.log q) := by
  unfold logPt
  split
  · intro h
    have ht := log_ok q⁻¹ h
    rw [Rat.cast_inv, Real.log_inv] at ht
    simp only [Rat.cast_neg]
    exact ⟨neg_le.mp ht.2, le_neg.mp ht.1⟩
  · exact log_ok q

theorem Mem.ln (hx : a.Mem x) (ok : a.lnOK) : a.ln.Mem (Real.log x) ∧ 0 < x := by
  simp only [lnOK,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have hl : 0 < (a.lo:ℝ) := by exact_mod_cast ok.1.1
  have hp := hl.trans_le hx.1
  exact ⟨⟨(logPt_ok _ ok.1.2).1.trans (Real.log_le_log hl hx.1),
    (Real.log_le_log hp hx.2).trans (logPt_ok _ ok.2).2⟩, hp⟩

end I
end MieCheck
