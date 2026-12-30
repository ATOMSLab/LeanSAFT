module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace LeanSAFT.PolynomialCertificate

/-- Interpret rational coefficients in ascending degree order. -/
@[expose] noncomputable def eval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * eval cs x

@[expose] def add : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add as bs

@[expose] def scale (a : ℚ) (cs : List ℚ) : List ℚ :=
  cs.map (a * ·)

@[expose] def mulLinear (a b : ℚ) (cs : List ℚ) : List ℚ :=
  add (scale a cs) (0 :: scale b cs)

@[expose] def onePlusPow : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mulLinear 1 1 (onePlusPow n)

/-- Numerator after substituting `(a + b*x)/(1+x)`, with the denominator cleared.
    Its coefficient signs can be checked in exact rational arithmetic. -/
@[expose] def transform (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => add (scale c (onePlusPow cs.length)) (mulLinear a b (transform a b cs))

private theorem eval_add (as bs : List ℚ) (x : ℝ) :
    eval (add as bs) x = eval as x + eval bs x := by
  induction as generalizing bs with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, eval]
    | cons b bs =>
      simp only [add, eval, Rat.cast_add, ih]
      ring

private theorem eval_scale (a : ℚ) (cs : List ℚ) (x : ℝ) :
    eval (scale a cs) x = (a : ℝ) * eval cs x := by
  induction cs with
  | nil => simp [scale, eval]
  | cons c cs ih =>
    simp only [scale, List.map_cons, eval, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem eval_mulLinear (a b : ℚ) (cs : List ℚ) (x : ℝ) :
    eval (mulLinear a b cs) x = ((a : ℝ) + (b : ℝ) * x) * eval cs x := by
  simp only [mulLinear, eval_add, eval_scale, eval, Rat.cast_zero]
  ring

private theorem eval_onePlusPow (n : ℕ) (x : ℝ) :
    eval (onePlusPow n) x = (1 + x) ^ n := by
  induction n with
  | zero => simp [onePlusPow, eval]
  | succ n ih => simp [onePlusPow, eval_mulLinear, ih, pow_succ, mul_comm]

private theorem eval_transform (a b : ℚ) (cs : List ℚ) {x : ℝ} (hx : 1 + x ≠ 0) :
    (1 + x) * eval (transform a b cs) x =
      (1 + x) ^ cs.length * eval cs (((a : ℝ) + (b : ℝ) * x) / (1 + x)) := by
  induction cs with
  | nil => simp [transform, eval]
  | cons c cs ih =>
    let y : ℝ := (a : ℝ) + (b : ℝ) * x
    change (1 + x) * eval (transform a b cs) x = (1 + x) ^ cs.length * eval cs (y / (1 + x)) at ih
    simp only [transform, eval_add, eval_scale, eval_onePlusPow, eval_mulLinear,
      List.length_cons, pow_succ, eval]
    change (1 + x) * ((c : ℝ) * (1 + x) ^ cs.length + y * eval (transform a b cs) x) =
      (1 + x) ^ cs.length * (1 + x) * ((c : ℝ) + y / (1 + x) * eval cs (y / (1 + x)))
    calc
      _ = (c : ℝ) * (1 + x) ^ cs.length * (1 + x) +
          y * ((1 + x) * eval (transform a b cs) x) := by ring
      _ = _ := by
        rw [ih]
        field_simp [hx]

private theorem eval_nonneg {cs : List ℚ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ eval cs x := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih =>
    exact add_nonneg (Rat.cast_nonneg.mpr (h c (by simp)))
      (mul_nonneg hx (ih (fun d hd => h d (by simp [hd]))))

private theorem eval_pos {cs : List ℚ} {x : ℝ} (hx : 0 ≤ x) (hne : cs ≠ [])
    (h : ∀ c ∈ cs, 0 < c) : 0 < eval cs x := by
  cases cs with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    exact add_pos_of_pos_of_nonneg (Rat.cast_pos.mpr (h c (by simp)))
      (mul_nonneg hx (eval_nonneg hx (fun d hd => (h d (by simp [hd])).le)))

/-- A strictly positive transformed coefficient list certifies the original
    polynomial on the half-open interval. Choose the right bound above the desired endpoint. -/
theorem pos_of_transform {a b : ℚ} {cs : List ℚ}
    (hne : transform a b cs ≠ [])
    (h : (transform a b cs).all (fun c => decide (0 < c)) = true)
    {r : ℝ} (ha : (a : ℝ) ≤ r) (hb : r < (b : ℝ)) : 0 < eval cs r := by
  let x := (r - (a : ℝ)) / ((b : ℝ) - r)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  have hD : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hr : ((a : ℝ) + (b : ℝ) * x) / (1 + x) = r := by
    apply (div_eq_iff hD.ne').mpr
    dsimp [x]
    field_simp [sub_ne_zero.mpr hb.ne']
    ring
  have hEval := eval_transform a b cs hD.ne'
  rw [hr] at hEval
  have hPositive : 0 < eval (transform a b cs) x :=
    eval_pos hx hne (fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc))
  have hMul : 0 < (1 + x) ^ cs.length * eval cs r := by
    rw [← hEval]
    exact mul_pos hD hPositive
  exact pos_of_mul_pos_right hMul (pow_nonneg hD.le _)

end LeanSAFT.PolynomialCertificate
