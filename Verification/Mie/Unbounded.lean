import Verification.Mie.Chain
import Verification.Mie.Global

/-!
# Unbounded fixed-pressure potential in the SAFT-VR Mie extrapolation

At fixed temperature and diameter write z = η = c * scale and s = 1-z.
The coefficient K is the limit of s³ times the dimensionless potential
log c + α_res(d,c) + p/(RT c). Only the chain and first dispersion terms
contribute to K. All formulae below use the same pressure convention
and diameter enclosure as Global.lean.

See Result, butane_unbounded and ethanol_unbounded for the quantifiers.
The trial densities approach the packing pole from below. They need not
solve the pressure equation. This is a statement about the extrapolated
homogeneous model, with no claim of a physical state near unit packing.
-/

noncomputable section
namespace MieCheck.Edge
open Filter Topology LeanSAFT LeanSAFT.Pure Chain Global Examples Coexistence

/-- Leading cubic coefficient in the gap s = 1 - η. -/
def Cubic (f : ℝ → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun s => s^3*f (1-s)) (𝓝[>] (0:ℝ)) (𝓝 b)

theorem gap : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem packing_limit : Tendsto (fun s : ℝ => 1-s) (𝓝[>] 0) (𝓝 1) := by
  simpa using gap.const_sub 1

variable {f g : ℝ → ℝ} {b c : ℝ}

theorem regular (hf : ContinuousAt f 1) : Cubic f 0 := by
  simpa [Cubic,Function.comp_def] using (gap.pow 3).mul (hf.tendsto.comp packing_limit)

theorem Cubic.add (hf : Cubic f b) (hg : Cubic g c) :
    Cubic (fun z => f z + g z) (b+c) := by
  unfold Cubic at *
  simpa only [mul_add] using hf.add hg

theorem Cubic.sub (hf : Cubic f b) (hg : Cubic g c) :
    Cubic (fun z => f z - g z) (b-c) := by
  unfold Cubic at *
  simpa only [mul_sub] using hf.sub hg

theorem Cubic.left (hf : Cubic f b) (hg : ContinuousAt g 1) :
    Cubic (fun z => g z*f z) (g 1*b) := by
  unfold Cubic at *
  refine ((hg.tendsto.comp packing_limit).mul hf).congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  ring

theorem Cubic.right (hf : Cubic f b) (hg : ContinuousAt g 1) :
    Cubic (fun z => f z*g z) (b*g 1) := by
  unfold Cubic at *
  simpa only [Function.comp_apply,mul_assoc] using hf.mul (hg.tendsto.comp packing_limit)

theorem quotient (hf : ContinuousAt f 1) :
    Cubic (fun z => f z/(1-z)^3) (f 1) := by
  refine (hf.tendsto.comp packing_limit).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [Function.comp_apply, sub_sub_cancel]
  field_simp

theorem spheres (m : ℝ) : Cubic (PC.spheres m) 0 := by
  have h := quotient (f := fun z => m*(4*z-3*z^2)*(1-z)) (by fun_prop)
  simp only [sub_self,mul_zero] at h
  unfold Cubic at *
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [PC.spheres,sub_sub_cancel]
  field_simp

def radialI (x l : ℝ) := -(x^(3-l) - 1) / (l-3)
def radialJ (x l : ℝ) := -(x^(4-l)*(l-3)-x^(3-l)*(l-4)-1) / ((l-3)*(l-4))
def pole (x l : ℝ) := x^l * ((1-1/2)*radialI x l - 1*(1+1)*4.5*radialJ x l)

set_option maxHeartbeats 800000 in
theorem moment (x : ℝ) {l : ℝ} (hl : Regular l) :
    Cubic (fun z => (Mie.integral z x l).1) (pole x l) := by
  let e := fun z => (eff l z).1
  have he : ContinuousAt e 1 := by unfold e eff Mie.polynomial; fun_prop
  have hn : 1-e 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl.2)
  have h3 : l-3 ≠ 0 := by linarith [hl.1]
  have h := regular (f := fun z => -(1-e z/2) / ((1-e z)^3 * (l-3)))
    (by fun_prop (disch := exact mul_ne_zero (pow_ne_zero _ hn) h3))
  have q := quotient (f := fun z => (1-z/2)*radialI x l - z*(z+1)*4.5*radialJ x l)
    (by fun_prop)
  have k := (h.add q).left (continuousAt_const (y := x^l))
  rw [zero_add] at k
  exact k

private theorem disp_core (m u C f₁ f₂ f₃ f₄ f₅ f₆ : ℝ)
    {w t : ℝ → ℝ} (hw : ContinuousAt w 1) (ht : ContinuousAt t 1)
    (hf : Cubic f b) (hg : Cubic g c) :
    Cubic (fun z => m*(t z*u*f z + t z*u^2*C*Mie.hsFactor z*g z*
      (1+(w z*f₁+w z^5*f₂+w z^8*f₃))/2 -
      w z*f₄*Real.exp (w z*(w z*f₆+f₅))*u^3)) (m*(t 1*u*b)) := by
  have hk : ContinuousAt Mie.hsFactor (1:ℝ) := by
    unfold Mie.hsFactor Mie.hsDen
    fun_prop (disch := norm_num)
  have h₁ := hf.left (g := fun z => t z*u) (by fun_prop)
  have h₂ := hg.left (g := fun z => t z*u^2*C*Mie.hsFactor z) (by fun_prop)
  have h₃ := h₂.right (g := fun z => 1+(w z*f₁+w z^5*f₂+w z^8*f₃)) (by fun_prop)
  have h₄ := h₃.right (continuousAt_const (y := (2:ℝ)⁻¹))
  have h₅ := regular (f := fun z => w z*f₄*Real.exp (w z*(w z*f₆+f₅))*u^3) (by fun_prop)
  have h := ((h₁.add h₄).sub h₅).left (continuousAt_const (y := m))
  have h0 : Mie.hsFactor (1:ℝ) = 0 := by norm_num [Mie.hsFactor]
  simpa only [div_eq_mul_inv,h0,mul_zero,zero_mul,add_zero,sub_zero] using h

theorem disp (m u α C : ℝ) {w t : ℝ → ℝ} (hw : ContinuousAt w 1)
    (ht : ContinuousAt t 1) (hf : Cubic f b) (hg : Cubic g c) :
    Cubic (fun z => Mie.dispersion m u α C (w z) (Mie.hsFactor z) (t z) (f z) (g z))
      (m*(t 1*u*b)) := by
  unfold Mie.dispersion
  dsimp only
  exact disp_core m u C _ _ _ _ _ _ hw ht hf hg

/-- The mass-action expression grows at most as a constant plus the radical.
This loose estimate suffices even for a coupling of order s⁻³. -/
theorem assoc_bound (k : ℝ) :
    -(2 + Real.sqrt (1+4*k)) ≤ association k ∧ association k ≤ 3 := by
  let y := Real.sqrt (1+4*k)
  let X := 2/(1+y)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hp : 0 < X := by unfold X; positivity
  have hu : X ≤ 2 := (div_le_iff₀ (by linarith : 0 < 1+y)).mpr (by linarith)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, show X⁻¹ = (1+y)/2 by unfold X; rw [inv_div]] at h
  change -(2+y) ≤ 2*Real.log X-X+1 ∧ 2*Real.log X-X+1 ≤ 3
  constructor <;> linarith [Real.log_le_sub_one_of_pos hp]

theorem assoc (hf : Cubic f b) : Cubic (fun z => association (f z)) 0 := by
  unfold Cubic at *
  have hs : Tendsto (fun s : ℝ => s^3) (𝓝[>] 0) (𝓝 0) := by simpa using gap.pow 3
  have hr : Tendsto (fun s => s^3 * Real.sqrt (1+4*f (1-s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := ((hs.mul hs).add ((hs.mul hf).const_mul 4)).sqrt
    simp only [zero_mul,mul_zero,add_zero,Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hpos
    have hp : 0 ≤ s^3 := (pow_pos (show 0 < s from hpos) _).le
    rw [show s^3*s^3 + 4*(s^3*(s^3*f (1-s))) = (s^3)^2*(1+4*f (1-s)) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]
  have hlo := ((hs.mul_const 2).add hr).neg
  have hhi := hs.mul_const 3
  simp only [zero_mul,add_zero,neg_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hpos
    have hp : 0 ≤ s^3 := (pow_pos (show 0 < s from hpos) _).le
    simpa only [mul_neg,mul_add] using mul_le_mul_of_nonneg_left (assoc_bound (f (1-s))).1 hp
  · filter_upwards [self_mem_nhdsWithin] with s hpos
    exact mul_le_mul_of_nonneg_left (assoc_bound (f (1-s))).2
      (pow_pos (show 0 < s from hpos) _).le

/-- Contribution of chain and the first dispersion term. -/
def coeff (m x u a r : ℝ) :=
  (1-m)*leading x + m*(12*Mie.prefactor r a*u*(pole x a - pole x r))

structure Exponents (a r : ℝ) : Prop where
  A : Regular a
  R : Regular r
  AA : Regular (2*a)
  AR : Regular (a+r)
  RR : Regular (2*r)

theorem coupling (εAB v : ℝ) :
    ∃ L, Cubic (fun z => if εAB == 0 then (0:ℝ) else z*v*PC.contact z) L := by
  by_cases h : (εAB == 0) = true
  · simp only [h,ite_true]
    exact ⟨0, regular continuousAt_const⟩
  · simp only [h,Bool.false_eq_true,ite_false]
    have q := quotient (f := fun z => 1-z/2) (by fun_prop)
    exact ⟨_, q.left (g := fun z => z*v) (by fun_prop)⟩

set_option maxHeartbeats 1200000 in
theorem scaled_model (m x u a r εAB v : ℝ) (hx : 1 < x) (h : Exponents a r) :
    let C := Mie.prefactor r a
    let α := C*(1/(a-3)-1/(r-3))
    let w := fun z => z*x^3
    let b₁ := fun z => (Mie.integral z x a).1 - (Mie.integral z x r).1
    let b₂ := fun z => (Mie.integral z x (2*a)).1 - 2*(Mie.integral z x (a+r)).1 +
      (Mie.integral z x (2*r)).1
    Cubic (fun z => PC.spheres m z + chain m x (numerator x a r u w) z +
      Mie.dispersion m u α C (w z) (Mie.hsFactor z) (12*z*C) (b₁ z) (b₂ z) +
      association (if εAB == 0 then 0 else z*v*PC.contact z)) (coeff m x u a r) := by
  intro C α w b₁ b₂
  have hw : ContinuousAt w 1 := by unfold w; fun_prop
  have hN := numerator_pole x u h.A h.R h.AA h.AR h.RR hw
  have hc : Cubic (chain m x (numerator x a r u w)) ((1-m)*leading x) :=
    chain_limit hN hx m
  have h₁ := (moment x h.A).sub (moment x h.R)
  have h₂ := ((moment x h.AA).sub
    ((moment x h.AR).left (continuousAt_const (y := (2:ℝ))))).add (moment x h.RR)
  have hD := disp m u α C hw (t := fun z => 12*z*C) (by fun_prop) h₁ h₂
  obtain ⟨_,hK⟩ := coupling εAB v
  have res := (((spheres m).add hc).add hD).add (assoc hK)
  rw [zero_add,mul_one,add_zero] at res
  exact res

def scale (m d : ℝ) := PC.packing Real.pi m (numberScale : ℝ) d

theorem packed (m d z : ℝ) (h : 0 < scale m d) :
    PC.packing Real.pi m (z / scale m d * numberScale) d = z := by
  rw [show PC.packing Real.pi m (z / scale m d * numberScale) d =
    z / scale m d * scale m d by unfold scale PC.packing; ring]
  exact div_mul_cancel₀ _ h.ne'

set_option maxHeartbeats 1800000 in
theorem residual_limit (m σ ε r a εAB radius T d : ℝ)
    (hd : 0 < d) (hs : 0 < scale m d) (hx : 1 < σ/d) (h : Exponents a r) :
    Cubic (fun z => Mie.atDiameter m σ ε r a εAB radius T (z / scale m d) d)
      (coeff m (σ/d) (ε/T) a r) := by
  let v := (numberScale : ℝ) / scale m d * (Real.exp (εAB/T)-1) *
    Mie.bondVolume σ (radius*σ) d
  have hl := scaled_model m (σ/d) (ε/T) a r εAB v hx h
  convert hl using 1
  funext z
  let ρ := z / scale m d * numberScale
  have hp : PC.packing Real.pi m ρ d = z := packed m d z hs
  have hw : PC.packing Real.pi m ρ σ = z*(σ/d)^3 := by
    calc
      _ = PC.packing Real.pi m ρ d * (σ/d)^3 := by unfold PC.packing; field_simp
      _ = _ := by rw [hp]
  have ht : ρ*m*d^3*2*Real.pi*Mie.prefactor r a = 12*z*Mie.prefactor r a := by
    rw [← hp]
    unfold PC.packing
    ring
  have hv : ρ * (Real.exp (εAB/T)-1) * Mie.bondVolume σ (radius*σ) d = z*v := by
    unfold ρ v
    ring
  have he := decomposition m σ ε r a εAB radius T (z / scale m d) d hd.ne'
  dsimp only at he
  unfold ρ at hp hw ht hv
  rw [he,hp,hw,ht,hv]

theorem divergent (hf : Cubic f b) (hb : b < 0) :
    Tendsto (fun s => f (1-s)) (𝓝[>] (0:ℝ)) atBot := by
  have hc : Tendsto (fun s : ℝ => s^3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using gap.pow 3, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos (show (0:ℝ) < s from hs) _
  unfold Cubic at hf
  refine (hf.neg_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [Function.comp_apply]
  field_simp

/-- Inverse of the linear packing relation at a fixed positive diameter. -/
def path (F : Fluid) (d z : ℝ) := z / scale F.m d

/-- Limiting coefficient of the full reduced potential. -/
def K (F : Fluid) (d : ℝ) :=
  coeff F.m ((F.bh.σ:ℝ)/d) ((F.bh.e:ℝ)/F.bh.T) (↑(6:ℚ)) F.bh.p


/-- Same reduced fixed-pressure potential used for the finite stability scan. -/
def G (F : Fluid) (d p : ℝ) := potential F.rt (F.A d) p

theorem pack_path (F : Fluid) {d : ℝ} (hs : 0 < scale F.m d) (z : ℝ) :
    eta F d (path F d z) = z := by
  have h := packed F.m d z hs
  unfold eta path
  refine Eq.trans ?_ h
  simp only [PC.packing,numberScale, Rat.cast_div,Rat.cast_ofNat]
  ring

/-- Including log c and p/(RT c) leaves the leading coefficient unchanged. -/
theorem full (F : Fluid) {d : ℝ} (p : ℝ) (hd : 0 < d) (hs : 0 < scale F.m d)
    (ht : 0 < (F.rt:ℝ)) (hx : 1 < (F.bh.σ:ℝ)/d)
    (h : Exponents ((6:ℚ):ℝ) F.bh.p) : Cubic (fun z => G F d p (path F d z)) (K F d) := by
  have hm := residual_limit (F.m:ℝ) F.bh.σ F.bh.e F.bh.p (↑(6:ℚ)) F.energy
    F.radius F.bh.T d hd hs hx h
  have h₀ : ContinuousAt (path F d) 1 := by unfold path; fun_prop
  have h₁ : 0 < path F d 1 := one_div_pos.mpr hs
  have hi := regular (f := fun z => Real.log (path F d z)) (h₀.log h₁.ne')
  have hp := regular (f := fun z => p/((F.rt:ℝ)*path F d z))
    (continuousAt_const.div (continuousAt_const.mul h₀) (mul_pos ht h₁).ne')
  have hv := (hi.add hm).add hp
  rw [zero_add,add_zero] at hv
  exact hv

/- Enclose the *sum* of cubic coefficients, keeping the complete diameter band.
All checks use the same interval primitives as the finite stability proof. -/
private def U : Inputs := ⟨J.const (I.pt 0),J.const (I.pt 0)⟩

private theorem read_mem {v : F} (q : V U v) (ok : q.read.ok) :
    q.read.a.v.Mem (v (↑(0:ℚ)) (↑(0:ℚ))) := by
  obtain ⟨_,h⟩ := q.sound ok (fun _ => (↑(0:ℚ):ℝ)) (fun _ => (↑(0:ℚ):ℝ))
  exact (h 0 (J.fixed (I.mem_pt 0)) (J.fixed (I.mem_pt 0))).2.1.1

private def boxPole (x l : Raw) :=
  let one := Raw.q 1
  let a := (Raw.q 3).sub l
  let b := (Raw.q 4).sub l
  let c := l.sub (Raw.q 3)
  let e := l.sub (Raw.q 4)
  let i := ((x.rp a).sub one).neg.div c
  let j := ((((x.rp b).mul c).sub ((x.rp a).mul e)).sub one).neg.div (c.mul e)
  (x.rp l).mul (((Raw.q (1/2)).mul i).sub ((Raw.q 9).mul j))

private def vPole {X L : F} (x : V U X) (l : V U L) :=
  let one := V.literal U 1 (x := 1) (by norm_num)
  let three := V.literal U 3 (x := 3) (by norm_num)
  let four := V.literal U 4 (x := 4) (by norm_num)
  let a := three.sub l
  let b := four.sub l
  let c := l.sub three
  let e := l.sub four
  let i := ((x.rp a).sub one).neg.div c
  let j := ((((x.rp b).mul c).sub ((x.rp a).mul e)).sub one).neg.div (c.mul e)
  let half := V.literal U (1/2) (x := 1-1/2) (by norm_num)
  let nine := V.literal U 9 (x := 1*(1+1)*4.5) (by norm_num)
  (x.rp l).mul ((half.mul i).sub (nine.mul j))

private theorem pole_read {X L : F} (x : V U X) (l : V U L) :
    (vPole x l).read = boxPole x.read l.read := by
  simp only [vPole,boxPole,V.read_mul,V.read_sub,V.read_div,V.read_rp,V.read_neg]
  rfl

def box (F : Fluid) :=
  let a := Raw.q 6
  let r := Raw.q F.bh.p
  let m := Raw.q F.m
  let x := (Raw.q F.bh.σ).div (Raw.fixed (band F))
  let u := (Raw.q F.bh.e).div (Raw.q F.bh.T)
  let l := ((Raw.q (5/6)).mul ((x.sub (Raw.q 1)).pow 2)).mul (x.add (Raw.q 2))
  let t := ((Raw.q 12).mul (Raw.prefactor r a)).mul u
  (((Raw.q 1).sub m).mul l).add (m.mul (t.mul ((boxPole x a).sub (boxPole x r))))

set_option maxHeartbeats 1200000 in
theorem box_mem {F : Fluid} {d : ℝ} (hd : (band F).Mem d) (ok : (box F).ok) :
    (box F).a.v.Mem (K F d) := by
  let a := V.q U 6
  let r := V.q U F.bh.p
  let m := V.q U F.m
  let x := (V.q U F.bh.σ).div (V.fixed U _ hd)
  let u := (V.q U F.bh.e).div (V.q U F.bh.T)
  let one := V.literal U 1 (x := 1) (by norm_num)
  let two := V.literal U 2 (x := 2) (by norm_num)
  let l := ((V.literal U (5/6) (x := 5/6) (by norm_num)).mul
    ((x.sub one).pow 2)).mul (x.add two)
  let t := ((V.literal U 12 (x := 12) (by norm_num)).mul (Check.prefactor r a)).mul u
  let v := ((one.sub m).mul l).add (m.mul (t.mul ((vPole x a).sub (vPole x r))))
  have he : v.read = box F := by
    simp only [v,l,t,box,V.read_mul,V.read_sub,V.read_add,V.read_pow,pole_read,read_prefactor]
    rfl
  rw [← he] at ok ⊢
  exact read_mem v ok

def enclosed (F : Fluid) (lo hi : ℚ) :=
  (box F).ok && decide (lo < (box F).a.v.lo ∧ (box F).a.v.hi < hi ∧ hi < 0)

/-- Remaining empirical fit denominators, in the order of Mie.dispersion. -/
def fits : List (ℚ × ℚ × ℚ) :=
  [(-2.467982,-0.50272,8.0956883),(-0.82376,-3.1935,3.709),
   (-2.7171,2.0883,0),(20.52142,-56.6377,40.53683),
   (1103.742,-3264.61,2556.181),(1390.2,-4518.2,4241.6)]

def alpha (r : ℝ) := Mie.prefactor r 6 * (1/(6-3) - 1/(r-3))
def fitDen (r : ℝ) (t : ℚ × ℚ × ℚ) :=
  Mie.polynomial (alpha r) 1 t.1 t.2.1 t.2.2

private def fitBox (r : ℚ) (t : ℚ × ℚ × ℚ) :=
  let one := Raw.q 1
  let a := Raw.q 6
  let b := Raw.q r
  let x := (Raw.prefactor b a).mul ((one.div (a.sub (Raw.q 3))).sub
    (one.div (b.sub (Raw.q 3))))
  Raw.polynomial x one (Raw.q t.1) (Raw.q t.2.1) (Raw.q t.2.2)

def fitsOK (r : ℚ) := fits.all (fun t => (fitBox r t).ok && (fitBox r t).a.v.nz)

theorem fits_safe {r : ℚ} (h : fitsOK r) (t : ℚ × ℚ × ℚ) (ht : t ∈ fits) :
    fitDen r t ≠ 0 := by
  have ok := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true] at ok
  let one := V.literal U 1 (x := 1) (by norm_num)
  let three := V.literal U 3 (x := 3) (by norm_num)
  let a := V.literal U 6 (x := 6) (by norm_num)
  let b := V.q U r
  let x := (Check.prefactor b a).mul ((one.div (a.sub three)).sub (one.div (b.sub three)))
  let v := Check.polynomial x one (V.q U t.1) (V.q U t.2.1) (V.q U t.2.2)
  have he : v.read = fitBox r t := by
    simp only [v,x,fitBox,read_polynomial,V.read_mul,read_prefactor,V.read_sub,V.read_div]
    rfl
  rw [← he] at ok
  exact ((read_mem v ok.1).inv ok.2).2

def bond (F : Fluid) (d : ℝ) :=
  Mie.bondVolume (F.bh.σ:ℝ) (F.radius* (F.bh.σ:ℝ)) d

def bondBox (F : Fluid) :=
  let σ := Raw.q F.bh.σ
  Raw.bondVolume σ ((Raw.q F.radius).mul σ) (Raw.fixed (band F))

def bondOK (F : Fluid) :=
  decide (F.energy = 0) || ((bondBox F).ok && decide (0 < (bondBox F).a.v.lo))

theorem bond_safe {F : Fluid} {d : ℝ} (hd : (band F).Mem d) (h : bondOK F) :
    F.energy = 0 ∨ 0 < bond F d := by
  simp only [bondOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · exact Or.inl h
  let σ := V.q U F.bh.σ
  let v := Check.bondVolume σ ((V.q U F.radius).mul σ) (V.fixed U _ hd)
  have he : v.read = bondBox F := by
    unfold v bondBox
    rw [read_bondVolume]
    rfl
  rw [← he] at h
  exact Or.inr (I.pos (read_mem v h.1) h.2)

/-- The moments stay away from their effective packing poles on a final
interval. The density at which this starts need not be known. -/
def Clear (r z : ℝ) :=
  (eff 6 z).1 < 1 ∧ (eff r z).1 < 1 ∧ (eff (2*6) z).1 < 1 ∧
  (eff (6+r) z).1 < 1 ∧ (eff (2*r) z).1 < 1

theorem clear_near {r : ℝ} (h : Clear r 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Clear r (1-s) := by
  have aux (l : ℝ) (hl : (eff l 1).1 < 1) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), (eff l (1-s)).1 < 1 := by
    have he : ContinuousAt (fun z => (eff l z).1) 1 := by
      unfold eff Mie.polynomial
      fun_prop
    exact (he.tendsto.comp packing_limit).eventually_lt_const hl
  exact (aux _ h.1).and ((aux _ h.2.1).and ((aux _ h.2.2.1).and
    ((aux _ h.2.2.2.1).and (aux _ h.2.2.2.2))))

/-- Diagnostic domain for trial states. In particular, divergence cannot
come from evaluating an effective packing denominator at zero. -/
def Trial (F : Fluid) (d c : ℝ) :=
  0 < c ∧ 0 < eta F d c ∧ eta F d c < 1 ∧ Clear F.bh.p (eta F d c)

def Allowed (F : Fluid) (d : ℝ) :=
  (band F).Mem d ∨ d = F.bh.exactD ∨ d = F.bh.gl F.bh.r₂ ∨ d = F.bh.d₂

theorem in_band {F : Fluid} {d : ℝ} (bh : Tight.Certified F.bh)
    (rule : glTest F.bh) (h : Allowed F d) : (band F).Mem d := by
  rcases h with h|rfl|rfl|rfl
  · exact h
  · have ha := bh _ (Or.inr (Or.inr (Or.inr rfl)))
    rw [abs_le] at ha
    norm_num [I.Mem,band]
    constructor <;> linarith
  · exact gl_ok rule
  · norm_num [I.Mem,band]

/-- Fixed imposed pressure, not a limit along stationary pressure roots. -/
def Result (F : Fluid) (lo hi : ℚ) : Prop :=
  (∀ t ∈ fits, fitDen F.bh.p t ≠ 0) ∧
  ∀ d, Allowed F d →
    (F.energy = 0 ∨ 0 < bond F d) ∧
    (lo:ℝ) < K F d ∧ K F d < (hi:ℝ) ∧ (hi:ℝ) < 0 ∧
    ∀ p : ℝ,
      Cubic (fun z => G F d p (path F d z)) (K F d) ∧
      Tendsto (fun s => G F d p (path F d (1-s))) (𝓝[>] (0:ℝ)) atBot ∧
      ¬ BddBelow (G F d p '' {c | Trial F d c})

theorem escape (F : Fluid) {d p : ℝ} (hs : 0 < scale F.m d)
    (hc : Clear F.bh.p 1)
    (h : Tendsto (fun s => G F d p (path F d (1-s))) (𝓝[>] (0:ℝ)) atBot) :
    ¬ BddBelow (G F d p '' {c | Trial F d c}) := by
  rw [not_bddBelow_iff]
  intro M
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hp,h₂,h₃,h₄⟩ := (hpos.and ((gap.eventually_lt_const zero_lt_one).and
    ((clear_near hc).and (h.eventually (eventually_lt_atBot M))))).exists
  refine ⟨_,⟨path F d (1-s),?_,rfl⟩,h₄⟩
  change Trial F d (path F d (1-s))
  unfold Trial
  rw [pack_path F hs]
  exact ⟨div_pos (sub_pos.mpr h₂) hs,sub_pos.mpr h₂,sub_lt_self _ hp,h₃⟩

def checks (F : Fluid) (lo hi : ℚ) :=
  decide (0 < F.m ∧ 0 < (band F).lo ∧ (band F).hi < F.bh.σ ∧ 0 < F.rt ∧
    6 < F.bh.p ∧ 0 ≤ F.energy) && fitsOK F.bh.p && bondOK F && enclosed F lo hi

theorem certify {F : Fluid} {lo hi : ℚ} (bh : Tight.Certified F.bh)
    (rule : glTest F.bh) (hc : Clear F.bh.p 1) (ok : checks F lo hi) :
    Result F lo hi := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hm,hd,hσ,ht,hr,_⟩,hfit⟩,hb⟩,he⟩ := ok
  refine ⟨fits_safe hfit,?_⟩
  intro d ha
  have h := in_band bh rule ha
  simp only [enclosed,Bool.and_eq_true,decide_eq_true_eq] at he
  have hk := box_mem h he.1
  have hu := hk.2.trans_lt (show ((box F).a.v.hi:ℝ) < hi by exact_mod_cast he.2.2.1)
  have hn : (hi:ℝ) < 0 := by exact_mod_cast he.2.2.2
  refine ⟨bond_safe h hb, lt_of_lt_of_le (by exact_mod_cast he.2.1) hk.1,hu,hn,?_⟩
  intro p
  have hp := I.pos h hd
  have hx := (one_lt_div hp).mpr (h.2.trans_lt (show ((band F).hi:ℝ) < F.bh.σ by
    exact_mod_cast hσ))
  have hs : 0 < scale F.m d := by
    have hm' : 0 < (F.m:ℝ) := by exact_mod_cast hm
    unfold scale PC.packing numberScale
    positivity
  have hr' : 6 < (F.bh.p:ℝ) := by exact_mod_cast hr
  have hex : Exponents ((6:ℚ):ℝ) F.bh.p := by
    norm_num only [Rat.cast_ofNat]
    exact ⟨⟨by norm_num,hc.1.ne⟩,⟨by linarith,hc.2.1.ne⟩,⟨by norm_num,hc.2.2.1.ne⟩,
      ⟨by linarith,hc.2.2.2.1.ne⟩,⟨by linarith,hc.2.2.2.2.ne⟩⟩
  have hscl := full F p hp hs (by exact_mod_cast ht) hx hex
  have hu' := divergent hscl (hu.trans hn)
  exact ⟨hscl,hu',escape F hs hc hu'⟩

theorem butane_unbounded : Result n_butane (-0.1041) (-0.1027) := by
  apply certify Tight.n_butane_tight (by native_decide)
  · norm_num [Clear,Examples.n_butane,Tight.n_butane,eff,Mie.polynomial]
  · native_decide

theorem ethanol_unbounded : Result Examples.ethanol (-0.1714) (-0.1673) := by
  apply certify Tight.ethanol_tight (by native_decide)
  · norm_num [Clear,Examples.ethanol,Tight.ethanol,eff,Mie.polynomial]
  · native_decide

#print axioms full
#print axioms certify
#print axioms butane_unbounded
#print axioms ethanol_unbounded

end MieCheck.Edge
