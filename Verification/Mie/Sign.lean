import Verification.Mie.Unbounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A sufficient sign criterion for the SAFT-VR Mie packing pole

Write H(l,x) = I_l(x)/2 - 9 J_l(x) with the radial moments of
Lafitte et al. (2013), Eqs. 28–29. Compare the weighted moments
x^l H(l,x) by differentiating their difference divided by x^r.
The intermediate exponent 2 is a calculus device only.
-/

noncomputable section
namespace MieCheck.Edge
open LeanSAFT LeanSAFT.Pure Chain Global Examples Coexistence Set Filter Topology

private def primitive (p t : ℝ) := (t^p-1)/p

private def H (l t : ℝ) :=
  (1/2+9)*primitive (3-l) t - 9*primitive (4-l) t

private theorem primitive_deriv {p t : ℝ} (hp : p ≠ 0) (ht : 0 < t) :
    HasDerivAt (primitive p) (t^(p-1)) t := by
  have h := ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht.ne')).sub_const 1).div_const p
  rw [mul_div_cancel_left₀ _ hp] at h
  exact h

private theorem H_deriv {l t : ℝ} (hl : l = 2 ∨ 4 < l) (ht : 0 < t) :
    HasDerivAt (H l) (t^(2-l)*(1/2-9*(t-1))) t := by
  have h3 := primitive_deriv (p := 3-l) (by rcases hl with h|h <;> linarith) ht
  have h4 := primitive_deriv (p := 4-l) (by rcases hl with h|h <;> linarith) ht
  convert (h3.const_mul (1/2+9)).fun_sub (h4.const_mul 9) using 1
  · rfl
  rw [show 3-l-1 = 2-l by ring,show 4-l-1 = 2-l+1 by ring,Real.rpow_add_one ht.ne']
  ring

private theorem H_one (l : ℝ) : H l 1 = 0 := by simp [H,primitive]

private theorem H_two_pos {x : ℝ} (hx : 1 < x) (hu : x < 10/9) : 0 < H 2 x := by
  have he : H 2 x = (x-1)*(10-9*x)/2 := by
    unfold H primitive
    rw [show (3:ℝ)-2 = 1 by norm_num,show (4:ℝ)-2 = (↑(2:ℕ):ℝ) by norm_num,
      Real.rpow_one,Real.rpow_natCast]
    ring
  rw [he]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

private theorem H_compare {a r x : ℝ} (ha : a = 2 ∨ 4 < a) (hr : 4 < r)
    (har : a < r) (hx : 1 < x) (hp : ∀ t ∈ Ioo 1 x, 0 < H a t) :
    x^(a-r)*H a x < H r x := by
  let D := fun t : ℝ => H r t - t^(a-r)*H a t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt D ((r-a)*t^(a-r-1)*H a t) t := by
    have h₁ := H_deriv (Or.inr hr) ht
    have h₂ := Real.hasDerivAt_rpow_const (p:=a-r) (Or.inl ht.ne')
    convert h₁.sub (h₂.mul (H_deriv ha ht)) using 1
    rw [show 2-r = (a-r)+(2-a) by ring,Real.rpow_add ht]
    ring
  have hm : StrictMonoOn D (Icc 1 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun t ht => (hd t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' := zero_lt_one.trans ht.1
      rw [(hd t ht').deriv]
      exact mul_pos (mul_pos (sub_pos.mpr har) (Real.rpow_pos_of_pos ht' _)) (hp t ht)
  have h := hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa only [D,H_one,mul_zero,sub_zero,sub_pos] using h

/-- At the endpoint H(2,10/9) vanishes. Strict positivity of H(l,10/9)
for l > 4 follows from the comparison on the open interval. -/
private theorem H_pos {l x : ℝ} (hl : 4 < l) (hx : 1 < x) (hu : x ≤ 10/9) :
    0 < H l x := by
  have h := H_compare (a := 2) (Or.inl rfl) hl (by linarith) hx
    (fun _ ht => H_two_pos ht.1 (ht.2.trans_le hu))
  have hn : 0 ≤ H 2 x := by
    rcases hu.eq_or_lt with h₀|h₀
    · rw [h₀]
      norm_num [H,primitive]
    · exact (H_two_pos hx h₀).le
  exact lt_of_le_of_lt (mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).le hn) h

private theorem pole_eq (x : ℝ) {l : ℝ} (hl : 4 < l) :
    pole x l = x^l * H l x := by
  have h₃ : l-3 ≠ 0 := by linarith
  have h₄ : l-4 ≠ 0 := by linarith
  unfold pole H primitive radialI radialJ
  rw [show 3-l = -(l-3) by ring,show 4-l = -(l-4) by ring]
  field_simp
  ring

theorem pole_lt {a r x : ℝ} (ha : 4 < a) (hr : a < r)
    (hx : 1 < x) (hu : x ≤ 10/9) : pole x a < pole x r := by
  have h := H_compare (Or.inr ha) (ha.trans hr) hr hx
    (fun _ ht => H_pos ha ht.1 (ht.2.le.trans hu))
  have hp := zero_lt_one.trans hx
  rw [pole_eq x ha,pole_eq x (ha.trans hr)]
  have h' := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hp r)
  rwa [← mul_assoc,← Real.rpow_add hp,show r+(a-r) = a by ring] at h'

/-- Analytic sign of the full coefficient. No fluid parameters are fitted
or sampled in this result. -/
theorem coeff_neg {m x u a r : ℝ} (hm : 1 ≤ m) (ht : 0 < u) (ha : 4 < a)
    (hr : a < r) (hx : 1 < x) (hu : x ≤ 10/9) : coeff m x u a r < 0 := by
  have hc := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (Chain.leading_pos hx).le
  have hC := Mie.prefactor_pos (by linarith : 0 < a) hr
  have hm' := zero_lt_one.trans_le hm
  unfold coeff
  exact add_neg_of_nonpos_of_neg hc (mul_neg_of_pos_of_neg hm'
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (pole_lt ha hr hx hu))))

#print axioms coeff_neg

/-- Reduced potential along the packing path, for real parameters. -/
def objective (m σ ε r a εAB radius T d rt p z : ℝ) :=
  let c := z / scale m d
  Real.log c + Mie.atDiameter m σ ε r a εAB radius T c d + p/(rt*c)

/-- Exactly the addend in Chain.decomposition at packing z. In particular
the ablation leaves m, the density conversion and dispersion untouched. -/
def connectivity (m x u a r z : ℝ) :=
  chain m x (numerator x a r u (fun y => y*x^3)) z

theorem monomer (x u a r z : ℝ) : connectivity 1 x u a r z = 0 := by
  simp [connectivity,chain]

def Falls (f : ℝ → ℝ) (k : ℝ) : Prop :=
  k < 0 ∧ Cubic f k ∧ Tendsto (fun s => f (1-s)) (𝓝[>] (0:ℝ)) atBot

def Both (m σ ε r a εAB radius T d rt : ℝ) : Prop :=
  let x := σ/d
  let u := ε/T
  ∀ p : ℝ,
    Falls (objective m σ ε r a εAB radius T d rt p) (coeff m x u a r) ∧
    Falls (fun z => objective m σ ε r a εAB radius T d rt p z -
      connectivity m x u a r z) (m*(12*Mie.prefactor r a*u*(pole x a - pole x r)))

/-- The same sign test gives divergence with and without connectivity. -/
theorem both {m σ ε r a εAB radius T d rt : ℝ} (hm : 1 ≤ m) (he : 0 < ε)
    (ht : 0 < T) (hrt : 0 < rt) (ha : 4 < a) (hr : a < r) (h : Exponents a r)
    (hd : 0 < d) (hx : 1 < σ/d) (hu : σ/d ≤ 10/9) :
    Both m σ ε r a εAB radius T d rt := by
  unfold Both
  intro x u p
  have hm' := zero_lt_one.trans_le hm
  have hs : 0 < scale m d := by unfold scale PC.packing numberScale; positivity
  have hA := residual_limit m σ ε r a εAB radius T d hd hs hx h
  have h₀ : ContinuousAt (fun z : ℝ => z / scale m d) 1 := by fun_prop
  have h₁ : 0 < 1 / scale m d := one_div_pos.mpr hs
  have hi := regular (f := fun z => Real.log (z / scale m d)) (h₀.log h₁.ne')
  have hp := regular (f := fun z => p/(rt*(z / scale m d)))
    (continuousAt_const.div (continuousAt_const.mul h₀) (mul_pos hrt h₁).ne')
  have hv := (hi.add hA).add hp
  rw [zero_add,add_zero] at hv
  have ht' : 0 < u := div_pos he ht
  have hk := coeff_neg hm ht' ha hr hx hu
  refine ⟨⟨hk,hv,divergent hv hk⟩,?_⟩
  have hw : ContinuousAt (fun y : ℝ => y*x^3) 1 := by fun_prop
  have hn := numerator_pole x u h.A h.R h.AA h.AR h.RR hw
  have hc : Cubic (connectivity m x u a r) ((1-m)*leading x) := chain_limit hn hx m
  have hv' := hv.sub hc
  change Cubic _ (coeff m x u a r - (1-m)*leading x) at hv'
  rw [coeff,add_sub_cancel_left] at hv'
  have hC := Mie.prefactor_pos (by linarith : 0 < a) hr
  have hk' : m*(12*Mie.prefactor r a*u*(pole x a - pole x r)) < 0 :=
    mul_neg_of_pos_of_neg hm' (mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.mpr (pole_lt ha hr hx hu)))
  exact ⟨hk',hv',divergent hv' hk'⟩

#print axioms both

section Temperature
open LeanSAFT.Mie

/-- Smaller T gives a larger exact BH diameter. The profile handles the
integrand's removable exceptional value at zero. -/
theorem bh_mono {σ r b v : ℝ} (hs : 0 < σ) (hr : 6 < r)
    (hb : 0 < b) (hv : b ≤ v) : exactBH σ r 6 b ≤ exactBH σ r 6 v := by
  rw [exact_eq,exact_eq]
  have h := decreasing (by norm_num) hr hb
  have k := decreasing (by norm_num) hr (hb.trans_le hv)
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    (monoInt h le_rfl zero_le_one le_rfl) (monoInt k le_rfl zero_le_one le_rfl) ?_) hs.le
  intro x hx
  by_cases h₀ : x = 0
  · simp [profile,h₀]
  have hp := lt_of_le_of_ne hx.1 (Ne.symm h₀)
  have hi : 1 ≤ x⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hp).mpr (by simpa using hx.2)
  have hz := sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hi hr.le)
  simp only [profile,ite_eq_right h₀,integrand]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hv hz))) _

theorem bh_lt {σ r b : ℝ} (hs : 0 < σ) (hr : 6 < r) (hb : 0 < b) :
    exactBH σ r 6 b < σ := by
  rw [exact_eq]
  apply mul_lt_of_lt_one_right hs
  have h := decreasing (by norm_num) hr hb
  have hl : (0:ℝ) < 1/2 := by norm_num
  have hu : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (monoInt h le_rfl hl.le hu) (monoInt h hl.le hu le_rfl)]
  have h₁ := (rectangle h le_rfl hl.le hu).2
  have h₂ := (rectangle h hl.le hu le_rfl).2
  have hv : profile r 6 b (1/2) < 1 := by
    rw [profile,ite_eq_right hl.ne']
    exact (integrand_bounds hr hb hl hu).2
  rw [profile,ite_eq_left rfl] at h₁
  linarith only [h₁,h₂,hv]

/-- Check only the hot endpoint. Monotonicity and strictness handle every
positive real temperature up to that endpoint. -/
def hot (σ r e t l : ℚ) :=
  let q := Tight.integralBox σ r (Tight.energyBox r e t) l 9
  q.ok && decide (9*σ ≤ 10*q.lo ∧ 0 < l ∧ l ≤ 1)

def sweep (m σ r e t : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → T ≤ t →
    Both m σ e r 6 0 0 T (exactBH σ r 6 (Mie.energy r e T)) ((Fluid.R:ℝ)*T)

theorem sweep_ok {σ r e t l : ℚ} {m : ℝ} (hm : 1 ≤ m) (hs : 0 < (σ:ℝ))
    (hr : 6 < (r:ℝ)) (he : 0 < (e:ℝ)) (h : Exponents 6 r)
    (ok : hot σ r e t l) : sweep m σ r e t := by
  intro T hT hle
  have hn := mul_pos (normalization_pos (by norm_num) hr) he
  have hb : 0 < Mie.energy r e t := div_pos hn (hT.trans_le hle)
  have hv : Mie.energy r e t ≤ Mie.energy r e T :=
    div_le_div_of_nonneg_left hn.le hT hle
  simp only [hot,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hq := Tight.integral_ok σ hr (Tight.energy_ok e t hr) hb
    (l:=l) (by exact_mod_cast ok.2.2.1) (by exact_mod_cast ok.2.2.2) 9 ok.1
  have hlow : 9*(σ:ℝ) ≤ 10*((Tight.integralBox σ r (Tight.energyBox r e t) l 9).lo:ℝ) := by
    exact_mod_cast ok.2.1
  have hbound := hq.1.trans (bh_mono hs hr hb hv)
  have hd : 0 < exactBH σ r 6 (Mie.energy r e T) := by linarith only [hbound,hlow,hs]
  exact both hm he hT (mul_pos (by norm_num [Fluid.R]) hT) (by norm_num) hr h hd
    ((one_lt_div hd).mpr (bh_lt hs hr (hb.trans_le hv)))
    ((div_le_iff₀ hd).mpr (by linarith only [hbound,hlow]))

end Temperature

namespace Alsaifi

/-- Table 1, DOI 10.1021/acs.iecr.8b04656. Our test temperature is 400 K.
The cutoff and diameter are the exact rationals of the Julia GL10 run.
We use the same record in both slots, not two independent evaluations. -/
def octaneCase : Tight.Case := ⟨4.4696,17.378,369.18,400,0.8488,11,
  7645291577151463/9007199254740992,7645291577151463/9007199254740992,
  4919431600663219/1125899906842624,4919431600663219/1125899906842624⟩

def octane : Fluid := ⟨octaneCase,2.6253,0,0⟩
def segment : Fluid := ⟨octaneCase,1,0,0⟩

theorem octane_tight : Tight.Certified octaneCase := Tight.accept (by native_decide)

private theorem exponents {r : ℝ} (hr : 6 < r) (hc : Clear r 1) : Exponents 6 r :=
  ⟨⟨by norm_num,hc.1.ne⟩,⟨by linarith,hc.2.1.ne⟩,⟨by norm_num,hc.2.2.1.ne⟩,
   ⟨by linarith,hc.2.2.2.1.ne⟩,⟨by linarith,hc.2.2.2.2.ne⟩⟩

private theorem clear_methane : Clear Examples.methane.bh.p 1 := by
  norm_num [Clear,Examples.methane,Tight.methane,eff,Mie.polynomial]

private theorem clear_octane : Clear octane.bh.p 1 := by
  norm_num [Clear,octane,octaneCase,eff,Mie.polynomial]

theorem methane_unbounded : Result Examples.methane (-0.0534) (-0.0522) :=
  certify Tight.methane_tight (by native_decide) clear_methane (by native_decide)

theorem octane_unbounded : Result octane (-0.1239) (-0.1224) :=
  certify octane_tight (by native_decide) clear_octane (by native_decide)

theorem segment_unbounded : Result segment (-0.0464) (-0.0458) :=
  certify octane_tight (by native_decide) clear_octane (by native_decide)

/-- Reuse the segment bound with the original multiplicity. This changes
only the coefficient of connectivity, not the segment density. -/
theorem octane_without_chain_bounds {d : ℝ} (hd : Allowed octane d) :
    let x := (octane.bh.σ:ℝ)/d
    let u := (octane.bh.e:ℝ)/octane.bh.T
    let r := (octane.bh.p:ℝ)
    let k := (octane.m:ℝ)*(12*Mie.prefactor r 6*u*(pole x 6 - pole x r))
    (-0.12182 < k ∧ k < -0.12023) := by
  intro x u r k
  have h := (segment_unbounded.2 d hd).2
  have hl : (-0.0464:ℝ) < K segment d := by simpa using h.1
  have hu : K segment d < (-0.0458:ℝ) := by simpa using h.2.1
  have he : k = 2.6253*K segment d := by
    unfold k x u r K coeff
    norm_num [octane,segment]
  rw [he]
  constructor <;> linarith only [hl,hu]

/-- Test the analytic condition across the diameter band independently
of the interval evaluation of K. -/
def guardBand (F : Fluid) :=
  decide (1 ≤ F.m ∧ 0 < (band F).lo ∧ (band F).hi < F.bh.σ ∧
    9*F.bh.σ ≤ 10*(band F).lo ∧ 0 < F.bh.e ∧ 0 < F.bh.T ∧ 6 < F.bh.p)

def atState (F : Fluid) : Prop :=
  ∀ d, Allowed F d → Both F.m F.bh.σ F.bh.e F.bh.p 6 F.energy F.radius F.bh.T d F.rt

theorem band_ok {F : Fluid} (bh : Tight.Certified F.bh) (rule : glTest F.bh)
    (hc : Clear F.bh.p 1) (ok : guardBand F) : atState F := by
  simp only [guardBand,decide_eq_true_eq] at ok
  obtain ⟨hm,hd,hσ,hu,he,ht,hr⟩ := ok
  intro d ha
  have h := in_band bh rule ha
  have hp := I.pos h hd
  have hx := (one_lt_div hp).mpr (h.2.trans_lt (show ((band F).hi:ℝ) < F.bh.σ by
    exact_mod_cast hσ))
  have hr' : 6 < (F.bh.p:ℝ) := by exact_mod_cast hr
  have hu' : 9*(F.bh.σ:ℝ) ≤ 10*((band F).lo:ℝ) := by exact_mod_cast hu
  have ht' : 0 < (F.rt:ℝ) := by
    unfold Fluid.rt
    exact_mod_cast mul_pos (show (0:ℚ) < Fluid.R by norm_num [Fluid.R]) ht
  exact both (by exact_mod_cast hm) (by exact_mod_cast he) (by exact_mod_cast ht) ht'
    (by norm_num) hr' (exponents hr' hc) hp hx
    ((div_le_iff₀ hp).mpr (by linarith only [hu',h.1]))

theorem methane_both : atState Examples.methane :=
  band_ok Tight.methane_tight (by native_decide) clear_methane (by native_decide)

theorem octane_both : atState octane :=
  band_ok octane_tight (by native_decide) clear_octane (by native_decide)

theorem methane_range : sweep 1 3.7412 12.65 153.36 600 := by
  have h := sweep_ok (σ:=3.7412) (r:=12.65) (e:=153.36) (t:=600) (l:=0.74)
    (m:=1) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (exponents (by norm_num) clear_methane) (by native_decide)
  simpa using h

theorem octane_range : sweep 2.6253 4.4696 17.378 369.18 1800 := by
  have h := sweep_ok (σ:=4.4696) (r:=17.378) (e:=369.18) (t:=1800) (l:=0.77)
    (m:=2.6253) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (exponents (by norm_num) clear_octane) (by native_decide)
  simpa using h

#print axioms octane_without_chain_bounds
#print axioms sweep_ok
#print axioms methane_range
#print axioms octane_range
#print axioms methane_both
#print axioms octane_both
#print axioms methane_unbounded
#print axioms octane_unbounded
#print axioms segment_unbounded

end Alsaifi

end MieCheck.Edge
