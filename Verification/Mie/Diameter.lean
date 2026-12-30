import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds

/- MieDiameter.lean -/

/-! First SAFT-VR Mie lemma, following IsmailThermoEngine/src/core/saftvrmie.jl.
The integration limit is a parameter. These are exact-decimal quadrature
weights and real powers. Neither Halley iteration nor quadrature error is
certified here. -/
namespace LeanSAFT.Mie
noncomputable section
def normalization (lr la : ℝ) := lr/(lr-la) * (lr/la)^(la/(lr-la))

theorem normalization_pos {lr la : ℝ} (ha : 3 < la) (hr : la < lr) :
    0 < normalization lr la := by
  have ha0 : 0 < la := by linarith
  have hr0 := ha0.trans hr
  have hd := sub_pos.mpr hr
  unfold normalization
  positivity

def integrand (lr la b r : ℝ) :=
  1 - Real.exp (-(((r⁻¹)^lr - (r⁻¹)^la)*b))

theorem integrand_bounds {lr la b r : ℝ} (hr : la < lr) (hb : 0 < b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ integrand lr la b r ∧ integrand lr la b r < 1 := by
  have hinv : 1 ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr0).mpr (by simpa)
  have hv := Real.rpow_le_rpow_of_exponent_le hinv hr.le
  unfold integrand
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (sub_nonneg.mpr hv) hb.le))), sub_lt_self _ (Real.exp_pos _)⟩

def rule : List (ℝ × ℝ) := [
  (-0.1488743389816312,0.2955242247147529),(0.1488743389816312,0.2955242247147529),
  (-0.4333953941292472,0.2692667193099963),(0.4333953941292472,0.2692667193099963),
  (-0.6794095682990244,0.219086362515982),(0.6794095682990244,0.219086362515982),
  (-0.8650633666889845,0.1494513491505806),(0.8650633666889845,0.1494513491505806),
  (-0.9739065285171717,0.0666713443086881),(0.9739065285171717,0.0666713443086881)]

def sample (lr la b r₀ : ℝ) (p : ℝ × ℝ) :=
  integrand lr la b ((1-r₀)/2*p.1+(1-r₀)/2+r₀) * p.2

def diameter (σ lr la b r₀ : ℝ) :=
  σ * (r₀ + (1-r₀)/2 * (rule.map (sample lr la b r₀)).sum)

theorem rule_valid : (∀ p ∈ rule, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2) ∧
    (rule.map Prod.snd).sum < 2 := by
  constructor
  · intro p hp
    simp only [rule,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · norm_num [rule]

theorem diameter_bounds {lr la b σ r₀ : ℝ} (hr : la < lr) (hb : 0 < b) (hs : 0 < σ)
    (h0 : 0 < r₀) (h1 : r₀ < 1) :
    0 < diameter σ lr la b r₀ ∧ diameter σ lr la b r₀ < σ := by
  have aux (L : List (ℝ × ℝ)) (h : ∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2) :
      0 ≤ (L.map (sample lr la b r₀)).sum ∧
      (L.map (sample lr la b r₀)).sum ≤ (L.map Prod.snd).sum := by
    induction L with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hl,hu,hw⟩ := h p (by simp)
      obtain ⟨a,d⟩ := ih (fun u hu => h u (by simp [hu]))
      obtain ⟨lo,up⟩ := integrand_bounds hr hb
        (r := (1-r₀)/2*p.1+(1-r₀)/2+r₀) (by nlinarith) (by nlinarith)
      simp only [List.map_cons,List.sum_cons,sample]
      exact ⟨add_nonneg (mul_nonneg lo hw) a,add_le_add (mul_le_of_le_one_left hw up.le) d⟩
  obtain ⟨lo,up⟩ := aux rule rule_valid.1
  have hsum := up.trans_lt rule_valid.2
  have hw : 0 < (1-r₀)/2 := by linarith
  unfold diameter
  exact ⟨mul_pos hs (by positivity), mul_lt_of_lt_one_right hs (by nlinarith)⟩
end
end LeanSAFT.Mie

/- ErrorBound.lean -/

namespace LeanSAFT.Mie
open MeasureTheory Set
noncomputable section

/-- Assign the limiting value at zero, where Lean's totalized inverse would
otherwise give a spurious point value. This endpoint does not enter the integral. -/
def profile (lr la b r : ℝ) := if r = 0 then 1 else integrand lr la b r

def exactBH (σ lr la b : ℝ) :=
  σ * ∫ x in (0:ℝ)..1, integrand lr la b x

theorem exact_eq (σ lr la b : ℝ) :
    exactBH σ lr la b = σ * ∫ x in (0:ℝ)..1, profile lr la b x := by
  unfold exactBH
  congr 1
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp [profile,hx.1.ne']

theorem decreasing {lr la b : ℝ} (ha : 0 < la) (hr : la < lr) (hb : 0 < b) :
    AntitoneOn (profile lr la b) (Icc 0 1) := by
  intro x hx y hy hxy
  by_cases h : x = 0
  · subst x
    by_cases h' : y = 0
    · subst y; exact le_rfl
    · rw [profile,ite_eq_right h',profile,ite_eq_left rfl]
      exact (integrand_bounds hr hb (lt_of_le_of_ne hy.1 (Ne.symm h')) hy.2).2.le
  have hx0 := lt_of_le_of_ne hx.1 (Ne.symm h)
  have hy0 := hx0.trans_le hxy
  have hi := show 1 ≤ y⁻¹ by rw [← one_div]; exact (le_div_iff₀ hy0).mpr (by simpa using hy.2)
  have hxy' := one_div_le_one_div_of_le hx0 hxy
  rw [one_div,one_div] at hxy'
  have hd := sub_pos.mpr hr
  have factor (z : ℝ) (hz : 0 < z) : z^lr-z^la = z^la*(z^(lr-la)-1) := by
    rw [mul_sub,mul_one,← Real.rpow_add hz,show la+(lr-la) = lr by ring]
  unfold profile
  rw [ite_eq_right hy0.ne',ite_eq_right h]
  unfold integrand
  refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hb.le))) _
  rw [factor _ (inv_pos.mpr hy0),factor _ (inv_pos.mpr hx0)]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) hxy' ha.le)
    (sub_le_sub (Real.rpow_le_rpow (by positivity) hxy' hd.le) le_rfl)
    (sub_nonneg.mpr (Real.one_le_rpow hi hd.le)) (by positivity)

theorem rectangle {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)*f b ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ (b-a)*f a := by
  have hs : AntitoneOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf.mono (Icc_subset_Icc ha hb)
  have hi : IntervalIntegrable f volume a b := hs.intervalIntegrable
  constructor
  · have low := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := f b)) hi
      (fun x hx => hf ⟨ha.trans hx.1,hx.2.trans hb⟩ ⟨ha.trans hab,hb⟩ hx.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using low
  · have high := intervalIntegral.integral_mono_on hab hi
      (intervalIntegrable_const (c := f a))
      (fun x hx => hf ⟨ha,hab.trans hb⟩ ⟨ha.trans hx.1,hx.2.trans hb⟩ hx.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using high
end
end LeanSAFT.Mie

namespace LeanSAFT.Mie
open MeasureTheory Set
noncomputable section

/-- Nodes in increasing order. Equality with the original sum is proved below. -/
def ordered : List (ℝ × ℝ) := [
  (-0.9739065285171717,0.0666713443086881),
  (-0.8650633666889845,0.1494513491505806),
  (-0.6794095682990244,0.219086362515982),
  (-0.4333953941292472,0.2692667193099963),
  (-0.1488743389816312,0.2955242247147529),
  (0.1488743389816312,0.2955242247147529),
  (0.4333953941292472,0.2692667193099963),
  (0.6794095682990244,0.219086362515982),
  (0.8650633666889845,0.1494513491505806),
  (0.9739065285171717,0.0666713443086881)]

/-- At each node compare the cumulative mass just before and after
the jump with the length measured from -1. -/
def tracks (D : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, w, [] => 2 ≤ w + D ∧ w ≤ 2 + D
  | a, w, p::ps => a ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1+1 ≤ w+D ∧
      w+p.2 ≤ p.1+1+D ∧ tracks D p.1 (w+p.2) ps

theorem mass : tracks 0.149 (-1) 0 ordered := by norm_num [ordered,tracks]

theorem reorder (g : ℝ × ℝ → ℝ) :
    (rule.map g).sum = (ordered.map g).sum := by
  simp only [rule,ordered,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ac_rfl

def atNode (r x : ℝ) := (1-r)/2*x+(1-r)/2+r
def evalRule (r : ℝ) (f : ℝ → ℝ) (l : List (ℝ × ℝ)) :=
  (1-r)/2 * (l.map (fun p => f (atNode r p.1) * p.2)).sum

theorem monoInt {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  have hh : AntitoneOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf.mono (Icc_subset_Icc ha hb)
  exact hh.intervalIntegrable

/-- Remaining quadrature error given a previously visited node a and mass w.
The inequalities telescope without any endpoint differentiability premise. -/
theorem remainder {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    {r D : ℝ} (hr : 0 < r) (hu : r < 1)
    (l : List (ℝ × ℝ)) {a w : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hw : w ≤ a+1+D) (ok : tracks D a w l) :
    let s := (1-r)/2
    let I := ∫ x in atNode r a..1, f x
    I - evalRule r f l ≤ s*(w+D-(a+1))*f (atNode r a) ∧
    evalRule r f l - I ≤ s*(a+1+D-w)*f (atNode r a) := by
  let s := (1-r)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have pos (x : ℝ) (h : x ∈ Icc (-1:ℝ) 1) : atNode r x ∈ Icc (0:ℝ) 1 := by
    unfold atNode
    constructor <;> nlinarith [h.1,h.2]
  induction l generalizing a w with
  | nil =>
    obtain ⟨he,_⟩ := ok
    have h := pos a ha
    have rect := rectangle hf h.1 h.2 le_rfl
    have h0 := hn _ h
    have hi := (mul_nonneg (sub_nonneg.mpr h.2) (hn 1 ⟨zero_le_one,le_rfl⟩)).trans rect.1
    simp only [evalRule,List.map_nil,List.sum_nil,mul_zero,sub_zero,zero_sub]
    constructor
    · refine rect.2.trans (mul_le_mul_of_nonneg_right ?_ h0)
      unfold atNode
      have aux := mul_nonneg hs (sub_nonneg.mpr he)
      unfold s at aux
      linarith only [aux]
    · exact le_trans (neg_nonpos.mpr hi) (mul_nonneg (mul_nonneg hs
        (sub_nonneg.mpr hw)) h0)
  | cons p ps ih =>
    obtain ⟨hax,hx,hl,hh,ht⟩ := ok
    have hp : p.1 ∈ Icc (-1:ℝ) 1 := ⟨ha.1.trans hax,hx⟩
    have h := pos a ha
    have k := pos p.1 hp
    have hle : atNode r a ≤ atNode r p.1 := by unfold atNode; nlinarith
    have hf' := hf h k hle
    have rect := rectangle hf h.1 hle k.2
    obtain ⟨lo,up⟩ := ih hp hh ht
    have cut := intervalIntegral.integral_add_adjacent_intervals
      (monoInt hf h.1 hle k.2) (monoInt hf k.1 k.2 le_rfl)
    have cons : evalRule r f (p::ps) =
        s * (f (atNode r p.1)*p.2) + evalRule r f ps := by
      simp only [evalRule,List.map_cons,List.sum_cons,mul_add,s]
    have delta : atNode r p.1 - atNode r a = s*(p.1-a) := by unfold atNode s; ring
    rw [delta] at rect
    dsimp only
    rw [← cut,cons]
    constructor
    · have aux := mul_le_mul_of_nonneg_left hf' (mul_nonneg hs (sub_nonneg.mpr hl))
      unfold s at *
      linarith only [lo,rect.2,aux]
    · have aux := mul_le_mul_of_nonneg_left hf' (mul_nonneg hs (sub_nonneg.mpr hw))
      unfold s at *
      linarith only [up,rect.1,aux]
end
end LeanSAFT.Mie

/- BH.lean -/
namespace LeanSAFT.Mie
open MeasureTheory Set
noncomputable section

def barrier (lr la b r : ℝ) := ((r⁻¹)^lr - (r⁻¹)^la)*b

theorem samples_eq {lr la b r : ℝ} (hr : 0 < r) (hu : r < 1) :
    evalRule r (profile lr la b) ordered =
    (1-r)/2 * (rule.map (sample lr la b r)).sum := by
  unfold evalRule
  rw [← reorder]
  congr 2
  apply List.map_congr_left
  intro p hp
  obtain ⟨hl,_,_⟩ := rule_valid.1 p hp
  have h : 0 < atNode r p.1 := by unfold atNode; nlinarith
  rw [profile,ite_eq_right h.ne']
  rfl

/-- Exact BH integral versus Julia's rectangular core plus its literal
ten-point rule, all evaluated over the reals at a supplied cutoff. -/
theorem bh_error {σ lr la b r : ℝ} (hs : 0 < σ) (ha : 0 < la) (hl : la < lr)
    (hb : 0 < b) (hr : 0 < r) (hu : r < 1) :
    |exactBH σ lr la b - diameter σ lr la b r| ≤
      σ * (r * Real.exp (-(barrier lr la b r)) + 0.0745*(1-r)) := by
  let f := profile lr la b
  have hf := decreasing ha hl hb
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ f x := by
    by_cases h : x = 0
    · simp [f,profile,h]
    · unfold f profile
      rw [ite_eq_right h]
      exact (integrand_bounds hl hb (lt_of_le_of_ne hx.1 (Ne.symm h)) hx.2).1
  have hcut : (∫ x in (0:ℝ)..r, f x) + (∫ x in r..1, f x) = ∫ x in (0:ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals (monoInt hf le_rfl hr.le hu.le)
      (monoInt hf hr.le hu.le le_rfl)
  have hzero : f 0 = 1 := by simp [f,profile]
  have hv : f r = 1 - Real.exp (-(barrier lr la b r)) := by
    simp [f,profile,hr.ne',integrand,barrier]
  have htail := rectangle hf le_rfl hr.le hu.le
  rw [show profile lr la b r = _ from hv, show profile lr la b 0 = _ from hzero] at htail
  have main := remainder hf hn hr hu ordered (a := -1) (w := 0)
    (by constructor <;> norm_num) (by norm_num) mass
  have start : atNode r (-1) = r := by unfold atNode; ring
  dsimp only at main
  rw [start] at main
  have bound : (1-r)/2 * (0 + 0.149 - (-1+1)) * f r ≤ 0.0745*(1-r) := by
    have hf1 := hf ⟨le_rfl,zero_le_one⟩ ⟨hr.le,hu.le⟩ hr.le
    change f r ≤ f 0 at hf1
    rw [hzero] at hf1
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hf1)]
  have up := main.1.trans bound
  have low := main.2.trans (show (1-r)/2 * (-1+1+0.149-0) * f r ≤ 0.0745*(1-r) by
    convert bound using 1; ring)
  rw [exact_eq,diameter,← samples_eq hr hu,← mul_sub,abs_mul,abs_of_pos hs,← hcut]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [abs_le]
  constructor
  · linarith only [low,htail.1]
  · linarith only [up,htail.2,mul_nonneg hr.le (Real.exp_pos (-(barrier lr la b r))).le]

end
end LeanSAFT.Mie

/- Fluids.lean -/
namespace LeanSAFT.Mie
open Set
noncomputable section

/-- Exact comparisons for fractional powers. Raise both sides to the
tenth power and round only the exponent down, with base at least one. -/
theorem lowerPower {x a w : ℝ} {n : ℕ} (hx : 1 ≤ x)
    (hn : (n:ℝ) ≤ a * 10) (hw : w^(10:ℕ) ≤ x^n) : w ≤ x^a := by
  have h0 : 0 ≤ x := by linarith
  apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Real.rpow_nonneg h0 _)
  refine hw.trans ?_
  rw [← Real.rpow_mul_natCast h0,← Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le hx hn

theorem exp32 : Real.exp (-32) ≤ 1/10000000000000 := by
  have he : (10000000000000:ℝ) ≤ Real.exp 32 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8 + 1)
      (Real.add_one_le_exp (1/8)) 256
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact le_trans (by norm_num) h
  rw [Real.exp_neg,one_div]
  exact (inv_anti₀ (by norm_num) he)

def energy (lr e T : ℝ) := normalization lr 6 * e / T

def CertifiedAt (σ lr e T L H B : ℝ) : Prop :=
  ∀ r ∈ Icc L H, |exactBH σ lr 6 (energy lr e T) - diameter σ lr 6 (energy lr e T) r| ≤ B

theorem certify {σ lr e T L H B w z : ℝ} {m n : ℕ}
    (hs : 0 < σ) (hr : 6 < lr) (he : 0 < e) (ht : 0 < T)
    (hl : 0 < L) (hh : H < 1) (hw : 0 ≤ w)
    (hm : (m:ℝ) ≤ 6/(lr-6)*10) (hm' : w^(10:ℕ) ≤ (lr/6)^m)
    (hn : (n:ℝ) ≤ lr*10) (hn' : z^(10:ℕ) ≤ (H⁻¹)^n)
    (hz : (H⁻¹)^(6:ℕ) ≤ z)
    (hb : 32 ≤ (z-(H⁻¹)^(6:ℕ)) * (lr/(lr-6)*w*e/T))
    (hB : σ * (1/10000000000000 + 0.0745*(1-L)) ≤ B) :
    CertifiedAt σ lr e T L H B := by
  intro r h
  have hp := hl.trans_le h.1
  have hu := h.2.trans_lt hh
  have hH := hp.trans_le h.2
  have ha := sub_pos.mpr hr
  have hrep : 0 < lr := by linarith
  have h1 := lowerPower (by linarith : 1 ≤ lr/6) hm hm'
  have hi : 1 ≤ H⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hH).mpr (by simpa using hh.le)
  have h2 := lowerPower hi hn hn'
  have h3 : lr/(lr-6)*w*e/T ≤ energy lr e T := by
    unfold energy normalization
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) he.le) ht.le
  have hpB : 0 < energy lr e T := div_pos (mul_pos (normalization_pos (by norm_num) hr) he) ht
  have h4 : 32 ≤ barrier lr 6 (energy lr e T) H := by
    unfold barrier
    rw [show (H⁻¹)^(6:ℝ) = (H⁻¹)^(6:ℕ) by norm_cast]
    exact hb.trans (mul_le_mul (sub_le_sub h2 le_rfl) h3 (by positivity)
      ((sub_nonneg.mpr hz).trans (sub_le_sub h2 le_rfl)))
  have h5 := decreasing (by norm_num : (0:ℝ) < 6) hr hpB
    (show r ∈ Icc (0:ℝ) 1 from ⟨hp.le,hu.le⟩) ⟨hH.le,hh.le⟩ h.2
  simp only [profile,ite_eq_right hp.ne',ite_eq_right hH.ne',integrand] at h5
  have hex : Real.exp (-(barrier lr 6 (energy lr e T) r)) ≤ 1/10000000000000 := by
    refine le_trans ?_ ((Real.exp_le_exp.mpr (neg_le_neg h4)).trans exp32)
    unfold barrier
    linarith only [h5]
  refine (bh_error hs (by norm_num) hr hpB hp hu).trans (le_trans ?_ hB)
  apply mul_le_mul_of_nonneg_left _ hs.le
  exact add_le_add ((mul_le_of_le_one_left (Real.exp_pos _).le hu.le).trans hex)
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h.1) (by norm_num))

theorem methane_error : CertifiedAt 3.7412 12.65 153.36 150 0.8174 0.8175 0.050895 := by
  apply certify (m := 9) (n := 126) (w := 1.9567) (z := 12.6664) <;> norm_num

theorem propane_error : CertifiedAt 3.9056 13.006 239.89 300 0.8075 0.8076 0.056012 := by
  apply certify (m := 8) (n := 130) (w := 1.8569) (z := 16.0859) <;> norm_num

theorem n_butane_error : CertifiedAt 4.0887 13.65 273.64 320 0.817 0.8171 0.055744 := by
  apply certify (m := 7) (n := 136) (w := 1.7778) (z := 15.5975) <;> norm_num

theorem ethanol_error : CertifiedAt 3.4914 7.6134 168.15 310.5 0.7092 0.7093 0.07564 := by
  apply certify (m := 37) (n := 76) (w := 2.4136) (z := 13.6048) <;> norm_num

theorem decane_error : CertifiedAt 4.589 18.885 400.79 400 0.8611 0.8612 0.047488 := by
  apply certify (m := 4) (n := 188) (w := 1.5819) (z := 16.5975) <;> norm_num








end
end LeanSAFT.Mie

/- Lower.lean -/
namespace Tight

/-- All rounding in the lower exponential approximation is downward.
Only the proposed log center below uses floating point. -/
def scale : ℤ := 10^32
def down (q : ℚ) : ℤ := ⌊q * (scale : ℚ)⌋
def decode (k : ℤ) : ℚ := (k:ℚ) / scale

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem down_le (q : ℚ) : ((decode (down q) : ℚ) : ℝ) ≤ (q : ℝ) := by
  have h : decode (down q) ≤ q :=
    (div_le_iff₀ (by norm_num [scale] : (0:ℚ) < scale)).mpr (Int.floor_le _)
  exact_mod_cast h

def sq (k : ℤ) := (k*k) / scale
theorem sq_le (k : ℤ) : (decode (sq k) : ℝ) ≤ (decode k : ℝ)^2 := by
  have hh : (sq k:ℝ) * scale ≤ (k:ℝ) * k := by
    exact_mod_cast Int.ediv_mul_le (k*k) (show scale ≠ 0 by norm_num [scale])
  have hs := scale_pos
  simp only [decode,Rat.cast_div,Rat.cast_intCast]
  rw [div_pow,pow_two (k:ℝ),pow_two (scale:ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hs).mpr hh) hs.le

def squares : ℕ → ℤ → ℤ
  | 0,k => k
  | n+1,k => sq (squares n k)

theorem squares_ok {k : ℤ} {x : ℝ} (hk : 0 ≤ k) (hx : (decode k:ℝ) ≤ Real.exp x)
    (n : ℕ) : 0 ≤ squares n k ∧ (decode (squares n k):ℝ) ≤ Real.exp (2^n*x) := by
  induction n with
  | zero => simpa [squares] using And.intro hk hx
  | succ n ih =>
    rw [squares, pow_succ', mul_assoc, two_mul, Real.exp_add]
    constructor
    · exact Int.ediv_nonneg (mul_self_nonneg _) (by norm_num [scale])
    · have hp : 0 ≤ (decode (squares n k):ℝ) := by
        have h := ih.1
        simp only [decode, Rat.cast_div,Rat.cast_intCast]
        exact div_nonneg (by exact_mod_cast h) scale_pos.le
      exact (sq_le _).trans (by rw [pow_two]; exact mul_self_le_mul_self hp ih.2)

def el (q : ℚ) : ℚ := decode (squares 48 (max 0 (down (1+q/(2^48)))))

theorem el_ok (q : ℚ) : (el q:ℝ) ≤ Real.exp q := by
  let w := (1+q/(2^48) : ℚ)
  have h : (decode (max 0 (down w)):ℝ) ≤ Real.exp ((q:ℝ)/(2^48)) := by
    rcases max_choice (0:ℤ) (down w) with h|h
    · rw [h]
      simpa [decode] using (Real.exp_pos ((q:ℝ)/(2^48))).le
    · rw [h]
      refine (down_le _).trans ?_
      simp only [w,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
      rw [add_comm]
      exact Real.add_one_le_exp _
  have h48 := (squares_ok (le_max_left _ _) h 48).2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^48 ≠ 0)] at h48
  exact h48

end Tight

/- Boxes.lean -/
namespace Tight

/-- A failed enclosure propagates to the final test. Multiplication here
is deliberately restricted to factors with nonnegative lower bounds. -/
structure B where
  lo : ℚ
  hi : ℚ
  ok : Bool
  deriving Repr

def B.C (a : B) (x : ℝ) := a.ok = true → (a.lo:ℝ) ≤ x ∧ x ≤ a.hi
def pt (q : ℚ) : B := ⟨q,q,true⟩
def B.add (a b : B) : B := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def B.sub (a b : B) : B := ⟨a.lo-b.hi,a.hi-b.lo,a.ok && b.ok⟩
def B.mul (a b : B) : B :=
  ⟨a.lo*b.lo,a.hi*b.hi,a.ok && b.ok && decide (0 ≤ a.lo ∧ 0 ≤ b.lo)⟩
def B.range (a b : B) : B := ⟨a.lo,b.hi,a.ok && b.ok⟩
def B.ex (a : B) : B :=
  let v := el (-a.hi)
  ⟨el a.lo,v⁻¹,a.ok && decide (0 < v)⟩

theorem point (q : ℚ) : (pt q).C (q:ℝ) := fun _ => ⟨le_rfl,le_rfl⟩
namespace B.C
variable {a b : B} {x y : ℝ}
theorem add (ha : a.C x) (hb : b.C y) : (a.add b).C (x+y) := by
  simp only [C,B.add,Bool.and_eq_true_iff,Rat.cast_add]
  rintro ⟨h,k⟩
  exact ⟨add_le_add (ha h).1 (hb k).1,add_le_add (ha h).2 (hb k).2⟩
theorem sub (ha : a.C x) (hb : b.C y) : (a.sub b).C (x-y) := by
  simp only [C,B.sub,Bool.and_eq_true_iff,Rat.cast_sub]
  rintro ⟨h,k⟩
  exact ⟨sub_le_sub (ha h).1 (hb k).2,sub_le_sub (ha h).2 (hb k).1⟩
theorem mul (ha : a.C x) (hb : b.C y) : (a.mul b).C (x*y) := by
  simp only [C,B.mul,Bool.and_eq_true_iff,Rat.cast_mul,decide_eq_true_eq]
  rintro ⟨⟨h,k⟩,hx,hy⟩
  have hx' : (0:ℝ) ≤ a.lo := by exact_mod_cast hx
  have hy' : (0:ℝ) ≤ b.lo := by exact_mod_cast hy
  exact ⟨mul_le_mul (ha h).1 (hb k).1 hy' (hx'.trans (ha h).1),
    mul_le_mul (ha h).2 (hb k).2 (hy'.trans (hb k).1) (hx'.trans ((ha h).1.trans (ha h).2))⟩
theorem range {z : ℝ} (ha : a.C x) (hb : b.C y) (hl : x ≤ z) (hu : z ≤ y) :
    (a.range b).C z := by
  intro h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(ha l).1.trans hl,hu.trans (hb r).2⟩
theorem ex (ha : a.C x) : a.ex.C (Real.exp x) := by
  simp only [C,B.ex,Bool.and_eq_true_iff,decide_eq_true_eq,Rat.cast_inv]
  rintro ⟨h,hp⟩
  refine ⟨(el_ok _).trans (Real.exp_le_exp.mpr (ha h).1),?_⟩
  have hpos : (0:ℝ) < el (-a.hi) := by exact_mod_cast hp
  have ht := el_ok (-a.hi)
  rw [Rat.cast_neg,Real.exp_neg] at ht
  exact (Real.exp_le_exp.mpr (ha h).2).trans (by simpa using inv_anti₀ hpos ht)
end B.C

/-- Approximate proposal only. Failure to prove both comparisons rejects the box. -/
def guess (q : ℚ) : ℚ :=
  let x := (⌊q*1000000000000⌋.toNat.toUInt64.toFloat / 1.0e12).log
  ((x*1.0e12).toUInt64.toNat : ℚ)/1000000000000

def lg (q : ℚ) : B :=
  let t := guess q
  let a := max 0 (t - 1/10000000000)
  let b := t + 1/10000000000
  ⟨a,b,decide (0 < q ∧ 1 ≤ q * el (-a) ∧ q ≤ el b)⟩

theorem log_ok (q : ℚ) : (lg q).C (Real.log q) := by
  let a := (lg q).lo
  let b := (lg q).hi
  intro h
  have hh : 0 < q ∧ 1 ≤ q * el (-a) ∧ q ≤ el b := of_decide_eq_true h
  have hp : (0:ℝ) < q := by exact_mod_cast hh.1
  have hu : (q:ℝ) ≤ el b := by exact_mod_cast hh.2.2
  have hl : (1:ℝ) ≤ (q:ℝ) * (el (-a):ℝ) := by exact_mod_cast hh.2.1
  constructor
  · have ht := hl.trans (mul_le_mul_of_nonneg_left (el_ok _) hp.le)
    rw [Rat.cast_neg,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at ht
    exact (Real.le_log_iff_exp_le hp).mpr ht
  · exact (Real.log_le_iff_le_exp hp).mpr (hu.trans (el_ok b))

def powerB (q a : ℚ) : B := ((lg q).mul (pt a)).ex
theorem power_ok {q : ℚ} (h : 0 < (q:ℝ)) (a : ℚ) :
    (powerB q a).C ((q:ℝ)^(a:ℝ)) := by
  rw [Real.rpow_def_of_pos h]
  exact ((log_ok q).mul (point a)).ex
end Tight

/- Grid.lean -/
namespace Tight
def energyBox (p e T : ℚ) :=
  ((pt (p/(p-6))).mul (powerB (p/6) (6/(p-6)))).mul (pt (e/T))

structure Sample where
  rep : B
  attr : B
  g : B

def sample (p : ℚ) (b : B) (x : ℚ) : Sample :=
  let u := powerB x⁻¹ p
  let v := pt ((x⁻¹)^6)
  ⟨u,v,((pt 0).sub ((u.sub v).mul b)).ex⟩

def slopes (p : ℚ) (b : B) (l h : ℚ) (i j : Sample) : B :=
  let m := ((pt p).mul (j.rep.range i.rep)).sub ((pt 6).mul (j.attr.range i.attr))
  (((i.g.range j.g).mul b).mul m).mul ((pt h⁻¹).range (pt l⁻¹))

def B.trim (a : B) : B :=
  ⟨decode (down a.lo), -decode (down (-a.hi)),a.ok⟩

def area (p : ℚ) (b : B) (l h : ℚ) (i j : Sample) : B :=
  let d := slopes p b l h i j
  (((pt (h-l)).mul i.g).add ((pt ((h-l)^2/2)).mul d)).trim

def grid (p : ℚ) (b : B) : ℕ → ℚ → ℚ → Sample → Sample → B
  | 0,l,h,i,j => area p b l h i j
  | n+1,l,h,i,j =>
    let m := (l+h)/2
    let k := sample p b m
    (grid p b n l m i k).add (grid p b n m h k j)

def integralBox (σ p : ℚ) (b : B) (start : ℚ) (n : ℕ) : B :=
  let i := sample p b start
  let j := sample p b 1
  let tail := (pt start).mul ((pt 0).range i.g)
  (pt σ).mul ((pt 1).sub (tail.add (grid p b n start 1 i j)))

def nodes : List (ℚ × ℚ) := [
  (-0.1488743389816312,0.2955242247147529),
  (0.1488743389816312,0.2955242247147529),
  (-0.4333953941292472,0.2692667193099963),
  (0.4333953941292472,0.2692667193099963),
  (-0.6794095682990244,0.219086362515982),
  (0.6794095682990244,0.219086362515982),
  (-0.8650633666889845,0.1494513491505806),
  (0.8650633666889845,0.1494513491505806),
  (-0.9739065285171717,0.0666713443086881),
  (0.9739065285171717,0.0666713443086881)]

def atQ (r t : ℚ) := (1-r)/2*t+(1-r)/2+r
def contributions (p : ℚ) (b : B) (r : ℚ) : List (ℚ × ℚ) → B
  | [] => pt 0
  | (t,w)::rest =>
    let x := atQ r t
    let v := ((pt 1).sub (sample p b x).g).mul (pt w)
    (v.add (contributions p b r rest)).trim

def ruleBox (σ p : ℚ) (b : B) (r : ℚ) :=
  (pt σ).mul ((pt r).add ((pt ((1-r)/2)).mul (contributions p b r nodes)))

end Tight

/- AnalysisBH.lean -/

namespace Tight
open MeasureTheory Set LeanSAFT.Mie
noncomputable section

def A (p x : ℝ) := (x⁻¹)^p
def G (p b x : ℝ) := Real.exp (-barrier p 6 b x)
def D (p b x : ℝ) := G p b x * b * (p*A p x-6*A 6 x) * x⁻¹

theorem dr (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (A p) (-(p*A p x)*x⁻¹) x := by
  have h := (((hasDerivAt_id' x).log hx.ne').neg.mul_const p).exp
  have he : A p x = Real.exp ((-Real.log x)*p) := by
    rw [A,Real.rpow_def_of_pos (by positivity),Real.log_inv]
  have hd : -(p*A p x)*x⁻¹ = Real.exp ((-Real.log x)*p)*(-(1/x)*p) := by rw [he]; ring
  rw [hd]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change 0 < y at hy
  change A p y = Real.exp ((-Real.log y)*p)
  rw [A,Real.rpow_def_of_pos (by positivity),Real.log_inv]

theorem rate (p b : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (G p b) (D p b x) x := by
  have h := (((dr p hx).fun_sub (dr 6 hx)).mul_const b).neg.exp
  have e : D p b x = G p b x * (-((-(p*A p x)*x⁻¹ - (-(6*A 6 x)*x⁻¹))*b)) := by
    unfold D
    ring
  rw [e]
  exact h

theorem rising {p b : ℝ} (hp : 6 < p) (hb : 0 < b) {x y : ℝ}
    (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) : G p b x ≤ G p b y := by
  have h1 := decreasing (by norm_num : (0:ℝ)<6) hp hb
    (show x ∈ Icc (0:ℝ) 1 from ⟨hx.le,h.trans hy⟩) ⟨hx.le.trans h,hy⟩ h
  simp only [profile,ite_eq_right hx.ne',ite_eq_right (hx.trans_le h).ne',integrand] at h1
  unfold G barrier
  linarith only [h1]

theorem intLine (a b c d : ℝ) :
    (∫ x in a..b, c+d*(x-a)) = (b-a)*c+((b-a)^2/2)*d := by
  have ident : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (fun t => t) (a+b)
  rw [add_sub_cancel_right,add_sub_cancel_left,intervalIntegral.integral_sub
    intervalIntegrable_const ident,intervalIntegral.integral_const,smul_eq_mul] at h
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((ident.sub intervalIntegrable_const).const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ident
    intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  linear_combination -d/2 * h

theorem panel {f f' : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Icc a b, L ≤ f' x ∧ f' x ≤ U) :
    (b-a)*f a+((b-a)^2/2)*L ≤ (∫ x in a..b, f x) ∧
    (∫ x in a..b, f x) ≤ (b-a)*f a+((b-a)^2/2)*U := by
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (uIcc a b) from by rw [uIcc_of_le hab]; exact hc).intervalIntegrable
  have hi (k : ℝ) : IntervalIntegrable (fun x => f a+k*(x-a)) volume a b :=
    (show Continuous (fun x : ℝ => f a+k*(x-a)) by fun_prop).intervalIntegrable _ _
  have bound (x : ℝ) (hx : x ∈ Icc a b) : f a+L*(x-a) ≤ f x ∧ f x ≤ f a+U*(x-a) := by
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f f' h (hc.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht => hd t ⟨ht.1.le,ht.2.le.trans hx.2⟩)
    have hz0 := hs z ⟨hz.1.le,hz.2.le.trans hx.2⟩
    rw [hz',le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at hz0
    constructor <;> linarith only [hz0.1,hz0.2]
  rw [← intLine,← intLine]
  exact ⟨intervalIntegral.integral_mono_on hab (hi _) hf (fun x hx => (bound x hx).1),
    intervalIntegral.integral_mono_on hab hf (hi _) (fun x hx => (bound x hx).2)⟩
end
end Tight

/- Panel.lean -/
namespace Tight
open Set MeasureTheory LeanSAFT.Mie

theorem B.C.trim {i : B} {x : ℝ} (h : i.C x) : i.trim.C x := by
  intro ok
  refine ⟨(down_le _).trans (h ok).1,(h ok).2.trans ?_⟩
  have t := down_le (-i.hi)
  simp only [B.trim,Rat.cast_neg] at t ⊢
  linarith

theorem energy_ok {p : ℚ} (e T : ℚ) (hp : 6 < (p:ℝ)) :
    (energyBox p e T).C (energy p e T) := by
  have h := power_ok (q:=p/6) (by push_cast; linarith) (6/(p-6))
  have v := ((point (p/(p-6))).mul h).mul (point (e/T))
  push_cast at v
  unfold energy normalization
  rw [mul_div_assoc]
  exact v

structure Valid (p b x : ℝ) (i : Sample) : Prop where
  rep : i.rep.C (A p x)
  attr : i.attr.C (A 6 x)
  g : i.g.C (G p b x)

variable {p x l h : ℚ} {b : B} {v : ℝ}
theorem sample_ok (hv : b.C v) (hx : 0 < (x:ℝ)) :
    Valid p v x (sample p b x) := by
  have hu := power_ok (q:=x⁻¹) (by rw [Rat.cast_inv]; exact inv_pos.mpr hx) p
  rw [Rat.cast_inv x] at hu
  have ht : (pt ((x⁻¹)^6)).C (A 6 x) := by
    have ht := point ((x⁻¹)^6)
    rw [Rat.cast_pow,Rat.cast_inv] at ht
    unfold A
    rw [show ((x:ℝ)⁻¹)^(6:ℝ) = ((x:ℝ)⁻¹)^(6:ℕ) by norm_cast]
    exact ht
  refine ⟨hu,ht,?_⟩
  have t := ((point 0).sub ((hu.sub ht).mul hv)).ex
  rw [Rat.cast_zero,zero_sub] at t
  exact t

theorem A_anti {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x ≤ y) :
    A p y ≤ A p x :=
  Real.rpow_le_rpow (inv_pos.mpr (hx.trans_le h)).le (inv_anti₀ hx h) hp.le

theorem slope_ok {i j : Sample} (hp : 6 < (p:ℝ)) (hv : b.C v) (hv0 : 0 < v)
    (hl : 0 < (l:ℝ)) (hh : (h:ℝ) ≤ 1) (hi : Valid p v l i) (hj : Valid p v h j)
    {z : ℝ} (hz : z ∈ Icc (l:ℝ) (h:ℝ)) :
    (slopes p b l h i j).C (D p v z) := by
  have hz0 := hl.trans_le hz.1
  have h1 := hi.g.range hj.g (rising hp hv0 hl hz.1 (hz.2.trans hh)) (rising hp hv0 hz0 hz.2 hh)
  have h2 := hj.rep.range hi.rep (A_anti (by linarith) hz0 hz.2) (A_anti (by linarith) hl hz.1)
  have h3 := hj.attr.range hi.attr (A_anti (by norm_num) hz0 hz.2) (A_anti (by norm_num) hl hz.1)
  have h4 : ((pt h⁻¹).range (pt l⁻¹)).C z⁻¹ :=
    (point _).range (point _) (by rw [Rat.cast_inv];exact inv_anti₀ hz0 hz.2)
      (by rw [Rat.cast_inv];exact inv_anti₀ hl hz.1)
  have t := ((h1.mul hv).mul (((point p).mul h2).sub ((point 6).mul h3))).mul h4
  rw [Rat.cast_ofNat] at t
  exact t

theorem area_ok {i j : Sample} (hp : 6 < (p:ℝ)) (hv : b.C v) (hv0 : 0 < v)
    (hl : 0 < (l:ℝ)) (hh : (h:ℝ) ≤ 1) (hord : (l:ℝ) ≤ h)
    (hi : Valid p v l i) (hj : Valid p v h j) :
    (area p b l h i j).C (∫ x in (l:ℝ)..(h:ℝ), G p v x) := by
  apply B.C.trim
  let s := slopes p b l h i j
  intro ok
  have sok : s.ok = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1).2
  have hd (x : ℝ) (hx : x ∈ Icc (l:ℝ) (h:ℝ)) :=
    rate p v (hl.trans_le hx.1)
  have k := panel hord hd (fun _ hz => slope_ok hp hv hv0 hl hh hi hj hz sok)
  have r1 := ((point (h-l)).mul hi.g).add ((point ((h-l)^2/2)).mul
    (show s.C (s.lo:ℝ) from fun _ => ⟨le_rfl,
      let w := slope_ok hp hv hv0 hl hh hi hj (z:=l) ⟨le_rfl,hord⟩ sok
      w.1.trans w.2⟩))
  have r2 := ((point (h-l)).mul hi.g).add ((point ((h-l)^2/2)).mul
    (show s.C (s.hi:ℝ) from fun _ => ⟨by
      have w := slope_ok hp hv hv0 hl hh hi hj (z:=l) ⟨le_rfl,hord⟩ sok
      exact w.1.trans w.2, le_rfl⟩))
  push_cast at r1 r2
  exact ⟨(r1 ok).1.trans k.1,k.2.trans (r2 ok).2⟩
end Tight

/- IntegralBH.lean -/
namespace Tight
open MeasureTheory Set LeanSAFT.Mie
variable {p l h : ℚ} {b : B} {v : ℝ}
theorem intG (p v : ℝ) {l h : ℝ} (hl : 0 < l) (hh : l ≤ h) :
    IntervalIntegrable (G p v) volume l h := by
  have hc : ContinuousOn (G p v) (Icc l h) := fun x hx =>
    (rate p v (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  rw [← uIcc_of_le hh] at hc
  exact hc.intervalIntegrable

theorem grid_ok (hp : 6 < (p:ℝ)) (hv : b.C v) (hv0 : 0 < v)
    (hl : 0 < (l:ℝ)) (hh : (h:ℝ) ≤ 1) (hord : (l:ℝ) ≤ h) (n : ℕ) :
    (grid p b n l h (sample p b l) (sample p b h)).C
      (∫ x in (l:ℝ)..(h:ℝ), G p v x) := by
  induction n generalizing l h with
  | zero => exact area_ok hp hv hv0 hl hh hord (sample_ok hv hl) (sample_ok hv (hl.trans_le hord))
  | succ n ih =>
    let m := (l+h)/2
    have lm : (l:ℝ) ≤ m := by unfold m; push_cast; linarith
    have mh : (m:ℝ) ≤ h := by unfold m; push_cast; linarith
    have hm := hl.trans_le lm
    have g := (ih hl (mh.trans hh) lm).add (ih hm hh mh)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intG _ _ hl lm) (intG _ _ hm mh)] at g
    exact g

theorem integral_ok (σ : ℚ) (hp : 6 < (p:ℝ)) (hv : b.C v) (hv0 : 0 < v)
    (hl : 0 < (l:ℝ)) (hu : (l:ℝ) ≤ 1) (n : ℕ) :
    (integralBox σ p b l n).C (exactBH σ p 6 v) := by
  let F := profile (p:ℝ) 6 v
  let I := ∫ x in (0:ℝ)..(l:ℝ), F x
  have hf := decreasing (by norm_num : (0:ℝ)<6) hp hv0
  have recb := rectangle hf le_rfl hl.le hu
  change (((l:ℝ)-0)*F l ≤ I ∧ I ≤ ((l:ℝ)-0)*F 0) at recb
  have g0 : F 0 = 1 := by simp [F,profile]
  have gl : F l = 1-G p v l := by simp [F,profile,hl.ne',integrand,G,barrier]
  rw [g0,gl] at recb
  have ht : ((pt l).mul ((pt 0).range (sample p b l).g)).C ((l:ℝ)-I) := by
    have h0 : ((0:ℚ):ℝ) ≤ ((l:ℝ)-I)/l := by
      rw [Rat.cast_zero]
      exact div_nonneg (by linarith [recb.2]) hl.le
    have h1 : ((l:ℝ)-I)/l ≤ G p v l := (div_le_iff₀ hl).mpr (by linarith [recb.1])
    have t := (point l).mul ((point 0).range (sample_ok (p:=p) hv hl).g h0 h1)
    rw [mul_div_cancel₀ _ hl.ne'] at t
    exact t
  have hg := grid_ok hp hv hv0 hl (h:=1) (by norm_num) (by simpa using hu) n
  have result := (point σ).mul ((point 1).sub (ht.add hg))
  rw [Rat.cast_one] at result
  have he : (∫ x in (l:ℝ)..1, F x) =
      (1-l) - (∫ x in (l:ℝ)..1, G p v x) := by
    have hh : (∫ x in (l:ℝ)..1, F x) = (∫ x in (l:ℝ)..1, 1-G p v x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      simp [F,profile,(hl.trans_le hx.1).ne',integrand,G,barrier]
    rw [hh,intervalIntegral.integral_sub intervalIntegrable_const (intG p v hl hu),
        intervalIntegral.integral_const,smul_eq_mul,mul_one]
  rw [exact_eq,← intervalIntegral.integral_add_adjacent_intervals
    (monoInt hf le_rfl hl.le hu) (monoInt hf hl.le hu le_rfl)]
  change (integralBox σ p b l n).C ((σ:ℝ)*(I+(∫ x in (l:ℝ)..1, F x)))
  rw [he]
  rw [show I + (1-(l:ℝ)-(∫ x in (l:ℝ)..1, G p v x)) =
    1-((l:ℝ)-I+(∫ x in (l:ℝ)..1, G p v x)) by ring]
  exact result
end Tight

/- QuadratureBH.lean -/
namespace Tight
open LeanSAFT.Mie
def liftNode (z : ℚ × ℚ) : ℝ × ℝ := (z.1,z.2)
theorem literal_rule : nodes.map liftNode = rule := by
  norm_num [nodes,liftNode,rule]

theorem contributions_ok {r p : ℚ} {v : ℝ} {b : B}
    (hr : 0 < (r:ℝ)) (hu : (r:ℝ) < 1) (hb : b.C v)
    (ns : List (ℚ × ℚ)) (hs : ∀ z ∈ ns, (-1:ℝ) ≤ z.1) :
    (contributions p b r ns).C (((ns.map liftNode).map (LeanSAFT.Mie.sample p 6 v r)).sum) := by
  induction ns with
  | nil =>
    simp only [List.map_nil,List.sum_nil,contributions]
    simpa only [Rat.cast_zero] using point 0
  | cons z ns ih =>
    obtain ⟨t,w⟩ := z
    have ht : (-1:ℝ) ≤ t := hs (t,w) (by simp)
    have hx : 0 < (atQ r t:ℝ) := by unfold atQ; push_cast; nlinarith
    have hg := (sample_ok (p:=p) hb hx).g
    have hq := (((point 1).sub hg).mul (point w)).add (ih (fun z hz => hs z (by simp [hz])))
    simp only [List.map_cons,List.sum_cons,contributions]
    apply B.C.trim
    simp only [LeanSAFT.Mie.sample,integrand,liftNode]
    unfold G barrier at hq
    simp only [atQ,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,
      Rat.cast_ofNat] at hq
    exact hq

theorem quadrature_ok {r p : ℚ} {v : ℝ} {b : B} (σ : ℚ)
    (hr : 0 < (r:ℝ)) (hu : (r:ℝ) < 1) (hb : b.C v) :
    (ruleBox σ p b r).C (diameter σ p 6 v r) := by
  have hn (z : ℚ × ℚ) (hz : z ∈ nodes) : (-1:ℝ) ≤ z.1 := by
    have hm : liftNode z ∈ rule := by rw [← literal_rule]; exact List.mem_map_of_mem hz
    exact (rule_valid.1 _ hm).1
  have hc := contributions_ok (p:=p) hr hu hb nodes hn
  rw [literal_rule] at hc
  have h := (point σ).mul ((point r).add ((point ((1-r)/2)).mul hc))
  push_cast at h
  exact h
end Tight

/- TestsBH.lean -/
namespace Tight
structure Case where
  σ : ℚ
  p : ℚ
  e : ℚ
  T : ℚ
  start : ℚ
  n : ℕ
  r₁ : ℚ
  r₂ : ℚ
  d₁ : ℚ
  d₂ : ℚ

def close (a : B) (d tol : ℚ) :=
  a.ok && decide (d-tol ≤ a.lo ∧ a.hi ≤ d+tol)

def check (c : Case) :=
  let b := energyBox c.p c.e c.T
  let g := integralBox c.σ c.p b c.start c.n
  let q₁ := ruleBox c.σ c.p b c.r₁
  let q₂ := ruleBox c.σ c.p b c.r₂
  [decide (0 < c.σ ∧ 6 < c.p ∧ 0 < c.e ∧ 0 < c.T ∧ 0 < c.start ∧ c.start < 1 ∧
           0 < c.r₁ ∧ c.r₁ < 1 ∧ 0 < c.r₂ ∧ c.r₂ < 1 ∧ 0 < c.d₁ ∧ c.d₁ ≤ c.σ),
   close g c.d₁ (9/10000000), close q₁ c.d₁ (1/10000000),
   close q₂ c.d₁ (1/10000000), close (pt c.d₂) c.d₁ (1/10000000)].all id
end Tight

/- Instances.lean -/
namespace Tight

def methane : Case := ⟨3.7412,12.65,153.36,150,0.8175,11,
  460177314116401/562949953421312,460177314116401/562949953421312,
  2051966170548923/562949953421312,2051966170548923/562949953421312⟩
theorem methane_checked : check methane = true := by native_decide

def propane : Case := ⟨3.9056,13.006,239.89,300,0.8076,11,
  3636813539820771/4503599627370496,3636813539820771/4503599627370496,
  1066307185938065/281474976710656,1066307185938065/281474976710656⟩
theorem propane_checked : check propane = true := by native_decide

def n_butane : Case := ⟨4.0887,13.65,273.64,320,0.8171,11,
  7359710442397909/9007199254740992,7359710442397909/9007199254740992,
  139859296173607/35184372088832,139859296173607/35184372088832⟩
theorem n_butane_checked : check n_butane = true := by native_decide

def ethanol : Case := ⟨3.4914,7.6134,168.15,310.5,0.7093,12,
  6388524846827351/9007199254740992,798565605853419/1125899906842624,
  7443708160581825/2251799813685248,3721854080290913/1125899906842624⟩
theorem ethanol_checked : check ethanol = true := by native_decide

def decane : Case := ⟨4.589,18.885,400.79,400,0.8612,11,
  7756197340906611/9007199254740992,7756197340906611/9007199254740992,
  5063549314421871/1125899906842624,5063549314421871/1125899906842624⟩
theorem decane_checked : check decane = true := by native_decide

end Tight

/- TightBH.lean -/

namespace Tight
open LeanSAFT.Mie
noncomputable section

def Case.exactD (c : Case) := exactBH c.σ c.p 6 (energy c.p c.e c.T)
def Case.gl (c : Case) (r : ℚ) := diameter c.σ c.p 6 (energy c.p c.e c.T) r

/-- The real GL10 expressions at both cutoffs, and both recorded
binary64 results treated as exact rationals, meet the same tolerance. -/
def Certified (c : Case) : Prop :=
  ∀ y : ℝ, y = c.gl c.r₁ ∨ y = c.gl c.r₂ ∨ y = c.d₁ ∨ y = c.d₂ →
    |c.exactD-y| ≤ 1/1000000

theorem close_ok {a : B} {d t : ℚ} {x : ℝ} (hc : a.C x) (ok : close a d t = true) :
    |x - (d:ℝ)| ≤ (t:ℝ) := by
  simp only [close,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have hl : (d:ℝ)-t ≤ a.lo := by exact_mod_cast ok.2.1
  have hh : (a.hi:ℝ) ≤ d+t := by exact_mod_cast ok.2.2
  have h := hc ok.1
  rw [abs_le]
  constructor <;> linarith only [hl,hh,h.1,h.2]

theorem accept {c : Case} (ok : check c = true) : Certified c := by
  simp only [check,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true_iff,and_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨_,hp,he,hT,hl,hu,h1,h2,h3,h4,_,_⟩,g,q1,q2,out⟩ := ok
  have hp' : 6 < (c.p:ℝ) := by exact_mod_cast hp
  have he' : 0 < (c.e:ℝ) := by exact_mod_cast he
  have hT' : 0 < (c.T:ℝ) := by exact_mod_cast hT
  have hb : 0 < energy c.p c.e c.T :=
    div_pos (mul_pos (normalization_pos (by norm_num) hp') he') hT'
  have H := energy_ok c.e c.T hp'
  have main := close_ok (integral_ok c.σ hp' H hb
    (l:=c.start) (by exact_mod_cast hl) (by exact_mod_cast hu.le) c.n) g
  have first := close_ok (quadrature_ok (r:=c.r₁) c.σ
    (by exact_mod_cast h1) (by exact_mod_cast h2) H) q1
  have second := close_ok (quadrature_ok (r:=c.r₂) c.σ
    (by exact_mod_cast h3) (by exact_mod_cast h4) H) q2
  have other := close_ok (point c.d₂) out
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at main first second other
  intro y hy
  have small : |y-(c.d₁:ℝ)| ≤ 1/10000000 := by
    rcases hy with rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · norm_num
    · exact other
  have h : |c.exactD - (c.d₁:ℝ)| ≤ 9/10000000 := main
  rw [abs_le] at h small ⊢
  constructor <;> linarith

theorem methane_tight : Certified methane := accept methane_checked
theorem propane_tight : Certified propane := accept propane_checked
theorem n_butane_tight : Certified n_butane := accept n_butane_checked
theorem ethanol_tight : Certified ethanol := accept ethanol_checked
theorem decane_tight : Certified decane := accept decane_checked







end
end Tight
