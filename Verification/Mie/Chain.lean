import LeanSAFT.Pure.MieTheory
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High-density asymptotics of the SAFT-VR Mie chain

Lafitte et al., J. Chem. Phys. 139, 154504 (2013), Eqs. 43–50, 62–66, 71.
Here z is the segment packing fraction, x = σ/d, and s = 1-z approaches
zero from above. This concerns the analytic continuation of the formula.
The two finite-density counterexamples are separate results in Stability.
-/

noncomputable section
namespace MieCheck.Chain
open Filter Topology LeanSAFT.Pure LeanSAFT

/-- Numerator of the rational part of Lafitte (2013), Eqs. 46–50. -/
def poly (z x : ℝ) :=
  z*(-39*z + 9*z^2 - 2*z^3 + 42)/6 +
  x*(z*(z^3+6*z-12)/2 + x*(-3*z^2*(1-z)/8 + x*z*(-z^3+3*z+3)/6))

def leading (x : ℝ) := 5/6 * (x-1)^2 * (x+2)

theorem factor (x : ℝ) : poly 1 x = leading x := by
  unfold poly leading
  ring

theorem leading_pos {x : ℝ} (hx : 1 < x) : 0 < leading x := by
  unfold leading
  have h : 0 < x-1 := by linarith
  have e : 0 < x+2 := by linarith
  positivity

theorem split_contact (s x : ℝ) :
    Mie.logContact (1-s) x = -Real.log s + poly (1-s) x / s^3 := by
  unfold Mie.logContact Mie.polynomial poly
  rw [sub_sub_cancel]
  rw [show ScalarLike.log (K := ℝ) = Real.log from rfl]
  ring

theorem poly_limit (x : ℝ) :
    Tendsto (fun s => poly (1-s) x) (𝓝[>] (0:ℝ)) (𝓝 (leading x)) := by
  have h : Continuous (fun s : ℝ => poly (1-s) x) := by unfold poly; fun_prop
  simpa only [sub_zero,factor] using
    (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto

theorem contact_limit (x : ℝ) :
    Tendsto (fun s => s^3*Mie.logContact (1-s) x) (𝓝[>] (0:ℝ)) (𝓝 (leading x)) := by
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (r := (3:ℕ)) (by norm_num)
  simp only [Real.rpow_natCast] at hl
  have h := (poly_limit x).sub hl
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [split_contact]
  field_simp
  ring


private theorem inverse_cube :
    Tendsto (fun s : ℝ => (s^3)⁻¹) (𝓝[>] 0) atTop := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun s : ℝ => s^3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow 3, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos (show (0:ℝ) < s from hs) _
  exact tendsto_inv_nhdsGT_zero.comp hc

/-- At most a fourth order pole, with a removable singularity after scaling. -/
def Pole4 (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousAt g 1 ∧ ∀ z, z ≠ 1 → (1-z)^4*f z = g z

theorem correction_limit {N : ℝ → ℝ} (hN : Pole4 N) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun s => s^3*(N (1-s)/Real.exp (Mie.logContact (1-s) x)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g, hg, he⟩ := hN
  have h : Tendsto (fun s : ℝ => 1-s) (𝓝[>] 0) (𝓝 1) := by
    have h' : Continuous (fun s : ℝ => 1-s) := by fun_prop
    simpa using (h'.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have ht := (poly_limit x).pos_mul_atTop (leading_pos hx) inverse_cube
  have hl := (hg.tendsto.comp h).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [Function.comp_apply, ← he (1-s) (by linarith), sub_sub_cancel,
    split_contact, Real.exp_add, Real.exp_neg, Real.exp_log hp, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def chain (m x : ℝ) (N : ℝ → ℝ) (z : ℝ) :=
  (1-m) * (Mie.logContact z x + N z / Real.exp (Mie.logContact z x))

theorem chain_limit {N : ℝ → ℝ} (hN : Pole4 N) {x : ℝ} (hx : 1 < x) (m : ℝ) :
    Tendsto (fun s => s^3*chain m x N (1-s)) (𝓝[>] (0:ℝ)) (𝓝 ((1-m)*leading x)) := by
  have h := ((contact_limit x).add (correction_limit hN hx)).const_mul (1-m)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold chain
  ring

theorem chain_atBot {N : ℝ → ℝ} (hN : Pole4 N) {x m : ℝ} (hx : 1 < x) (hm : 1 < m) :
    Tendsto (fun s => chain m x N (1-s)) (𝓝[>] (0:ℝ)) atBot := by
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hm) (leading_pos hx)
  refine ((chain_limit hN hx m).neg_mul_atTop hn inverse_cube).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  field_simp


section
variable {f g : ℝ → ℝ}

theorem Pole4.add (hf : Pole4 f) (hg : Pole4 g) : Pole4 (fun z => f z + g z) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨fun z => F z + G z, hF.add hG, fun z hz => by rw [mul_add,eF z hz,eG z hz]⟩

theorem Pole4.sub (hf : Pole4 f) (hg : Pole4 g) : Pole4 (fun z => f z - g z) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨fun z => F z - G z, hF.sub hG, fun z hz => by rw [mul_sub,eF z hz,eG z hz]⟩

theorem Pole4.left (hf : Pole4 f) (hg : ContinuousAt g 1) : Pole4 (fun z => g z * f z) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨fun z => g z * F z, hg.mul hF, fun z hz => by dsimp; rw [← eF z hz]; ring⟩

theorem Pole4.right (hf : Pole4 f) (hg : ContinuousAt g 1) : Pole4 (fun z => f z * g z) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨fun z => F z * g z, hF.mul hg, fun z hz => by dsimp; rw [← eF z hz, mul_assoc]⟩

private theorem scaled3 (k : ℝ) (hf : ContinuousAt f 1) (hg : ContinuousAt g 1) :
    Pole4 (fun z => k*(f z + g z/(1-z)^3)) := by
  refine ⟨fun z => k*((1-z)^4*f z + (1-z)*g z), by fun_prop, fun z hz => ?_⟩
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp

private theorem scaled4 (k : ℝ) (hf : ContinuousAt f 1) (hg : ContinuousAt g 1) :
    Pole4 (fun z => k*(f z + g z/(1-z)^4)) := by
  refine ⟨fun z => k*((1-z)^4*f z + g z), by fun_prop, fun z hz => ?_⟩
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp
end

/-- Coefficients of the effective packing polynomial in Eqs. 40–41. -/
def eff (l z : ℝ) : ℝ × ℝ :=
  let p := Mie.polynomial (1/l)
  let c1 := p 0.81096 1.7888 (-37.578) 92.284
  let c2 := p 1.0205 (-19.341) 151.26 (-463.50)
  let c3 := p (-1.9057) 22.845 (-228.14) 973.92
  let c4 := p 1.0885 (-6.1962) 106.98 (-677.64)
  (z * Mie.polynomial z c1 c2 c3 c4, Mie.polynomial z c1 (2*c2) (3*c3) (4*c4))

def Regular (l : ℝ) := 4 < l ∧ (eff l 1).1 ≠ 1

set_option maxHeartbeats 800000 in
theorem moments (x : ℝ) {l : ℝ} (hl : Regular l) :
    Pole4 (fun z => (Mie.integral z x l).1) ∧ Pole4 (fun z => (Mie.integral z x l).2) := by
  let e := fun z => (eff l z).1
  let de := fun z => (eff l z).2
  have he : ContinuousAt e 1 := by unfold e eff Mie.polynomial; fun_prop
  have hd : ContinuousAt de 1 := by unfold de eff Mie.polynomial; fun_prop
  have hn : 1-e 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl.2)
  have h3 : l-3 ≠ 0 := by linarith [hl.1]
  let i := -(ScalarLike.rpow x (3-l) - 1) / (l-3)
  let j := -(ScalarLike.rpow x (4-l) * (l-3) - ScalarLike.rpow x (3-l) * (l-4) - 1) / ((l-3)*(l-4))
  constructor
  · exact scaled3 (ScalarLike.rpow x l)
      (f := fun z => -(1-e z/2) / ((1-e z)^3 * (l-3)))
      (g := fun z => (1-z/2)*i - z*(z+1)*4.5*j)
      (by fun_prop (disch := exact mul_ne_zero (pow_ne_zero _ hn) h3)) (by fun_prop)
  · exact scaled4 (ScalarLike.rpow x l)
      (f := fun z => -(2.5-e z)*de z / ((l-3)*(1-e z)^4))
      (g := fun z => (2.5-z)*i - 4.5*(1+4*z+z^2)*j)
      (by fun_prop (disch := exact mul_ne_zero h3 (pow_ne_zero _ hn))) (by fun_prop)


/-- Perturbation numerator used by atDiameter. The argument w is the
density computed using σ instead of d, so w(z) = z*x³ for a pure fluid. -/
def numerator (x a r u : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  let C := Mie.prefactor r a
  let α := C * (1/(a-3) - 1/(r-3))
  let aa := Mie.integral z x a
  let rr := Mie.integral z x r
  let aa2 := Mie.integral z x (2*a)
  let ar := Mie.integral z x (a+r)
  let rr2 := Mie.integral z x (2*r)
  let b1 := aa.1 - rr.1
  let db1 := aa.2 - rr.2
  let b2 := aa2.1 - 2*ar.1 + rr2.1
  let db2 := aa2.2 - 2*ar.2 + rr2.2
  let k := Mie.hsFactor z
  let g1 := C*(3*(b1+z*db1) - (aa.1*a - rr.1*r))
  let g2 := C^2 * (3/2*(k*b2 + z*(Mie.hsSlope z*b2 + k*db2)) -
    (rr2.1*r - ar.1*(a+r) + aa2.1*a)*k)
  let f := Real.exp (20*(0.57-α))
  let gamma := w z*(Real.exp u-1)*10*(1-(f-1)/(f+1))*Real.exp (-w z*6.7 - w z^2*8)
  u*g1 + u^2*g2*(1+gamma)

set_option maxHeartbeats 1200000 in
theorem numerator_pole (x u : ℝ) {a r : ℝ} (ha : Regular a) (hr : Regular r)
    (haa : Regular (2*a)) (har : Regular (a+r)) (hrr : Regular (2*r))
    {w : ℝ → ℝ} (hw : ContinuousAt w 1) : Pole4 (numerator x a r u w) := by
  obtain ⟨A, dA⟩ := moments x ha
  obtain ⟨R, dR⟩ := moments x hr
  obtain ⟨AA, dAA⟩ := moments x haa
  obtain ⟨AR, dAR⟩ := moments x har
  obtain ⟨RR, dRR⟩ := moments x hrr
  have hk : ContinuousAt Mie.hsFactor (1:ℝ) := by
    unfold Mie.hsFactor Mie.hsDen
    fun_prop (disch := norm_num)
  have hd : ContinuousAt Mie.hsSlope (1:ℝ) := by
    unfold Mie.hsSlope Mie.hsDen
    fun_prop (disch := norm_num)
  have b := (AA.sub (AR.left (continuousAt_const (y := (2:ℝ))))).add RR
  have db := (dAA.sub (dAR.left (continuousAt_const (y := (2:ℝ))))).add dRR
  let C := Mie.prefactor r a
  have g₁ := ((((A.sub R).add ((dA.sub dR).left continuousAt_id)).left
    (continuousAt_const (y := (3:ℝ)))).sub ((A.right (continuousAt_const (y := a))).sub
      (R.right (continuousAt_const (y := r))))).left (continuousAt_const (y := C))
  have g₂ := ((((b.left hk).add (((b.left hd).add (db.left hk)).left continuousAt_id)).left
    (continuousAt_const (y := (3/2:ℝ)))).sub ((((RR.right (continuousAt_const (y := r))).sub
    (AR.right (continuousAt_const (y := a+r)))).add
    (AA.right (continuousAt_const (y := a)))).right hk)).left (continuousAt_const (y := C^2))
  let f := Real.exp (20*(0.57-C*(1/(a-3) - 1/(r-3))))
  let γ := fun z => w z*(Real.exp u-1)*10*(1-(f-1)/(f+1))*Real.exp (-w z*6.7 - w z^2*8)
  have hg : ContinuousAt (fun z => 1+γ z) 1 := by unfold γ; fun_prop
  exact (g₁.left (continuousAt_const (y := u))).add
    ((g₂.left (continuousAt_const (y := u^2))).right hg)

theorem butane {x : ℝ} (hx : 1 < x) (u : ℝ) :
    Tendsto (fun s => chain 1.8514 x (numerator x 6 13.65 u (fun z => z*x^3)) (1-s))
      (𝓝[>] (0:ℝ)) atBot := by
  refine chain_atBot ?_ hx (by norm_num)
  apply numerator_pole
  all_goals first | fun_prop | norm_num [Regular, eff, Mie.polynomial]

theorem ethanol {x : ℝ} (hx : 1 < x) (u : ℝ) :
    Tendsto (fun s => chain 1.96 x (numerator x 6 7.6134 u (fun z => z*x^3)) (1-s))
      (𝓝[>] (0:ℝ)) atBot := by
  refine chain_atBot ?_ hx (by norm_num)
  apply numerator_pole
  all_goals first | fun_prop | norm_num [Regular, eff, Mie.polynomial]



set_option maxHeartbeats 800000 in
/-- The scaled-density expression analyzed here is the chain summand of
the full executable formula specialized to ℝ. -/
theorem decomposition (m σ ε r a εAB radiusRatio T c d : ℝ) (hd : d ≠ 0) :
    let C := Mie.prefactor r a
    let α := C*(1/(a-3)-1/(r-3))
    let x := σ/d
    let ρ := c * numberScale
    let z := PC.packing Real.pi m ρ d
    let zb := PC.packing Real.pi m ρ σ
    let b1 := (Mie.integral z x a).1 - (Mie.integral z x r).1
    let b2 := (Mie.integral z x (2*a)).1 - 2*(Mie.integral z x (a+r)).1 +
      (Mie.integral z x (2*r)).1
    let disp := Mie.dispersion m (ε/T) α C zb (Mie.hsFactor z) (ρ*m*d^3*2*Real.pi*C) b1 b2
    let k := if εAB == 0 then 0 else
      ρ * (Real.exp (εAB/T)-1) * Mie.bondVolume σ (radiusRatio*σ) d * PC.contact z
    Mie.atDiameter m σ ε r a εAB radiusRatio T c d =
      PC.spheres m z + chain m x (numerator x a r (ε/T) (fun y => y*x^3)) z +
        disp + association k := by
  intro C α x ρ z zb b1 b2 disp k
  have hw : z*x^3 = zb := by
    unfold z x zb PC.packing
    field_simp
  have h : numerator x a r (ε/T) (fun y => y*x^3) z =
      numerator x a r (ε/T) (fun _ => zb) z := by
    unfold numerator
    dsimp only
    rw [hw]
  unfold chain
  rw [h]
  rfl

#print axioms decomposition

#print axioms butane
#print axioms ethanol
end MieCheck.Chain
