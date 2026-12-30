import Verification.Mie.IsobarScaled
import Verification.Mie.Unbounded

/-!
# Exhaustive pressure roots for n-octane at 100 K and 101325 Pa

See ISOBARS.md for parameter sources and derivation. The results
`six_in_band` and `six_densities` quantify over every diameter in the
certified band. The last two corollaries specialize to the BH integral.

z = packing, s = 1-z. The components are s³ times the non-chain residual,
the polynomial part of log contact multiplied by s³, and s⁴ times the
contact correction numerator. This reorganization is exact for 0 < z < 1.
-/
namespace MieCheck.Six
open LeanSAFT LeanSAFT.Pure Set Filter Topology Isobar Examples

noncomputable section
open LeanSAFT.Pure.Mie

def cap (s w : ℝ) : ℝ :=
  let h0 := 5/6*w^2*(w+3)
  let h1 := -3/8+w*(-21/4+w*(-23/8-5/6*w))
  let h2 := 9/4+w*(6+w*(-3/4-w/2))
  let h3 := -15/8+w*(-3/4+w*(13/8+2/3*w))
  let h4 := -(w^2)*(1/2+w/6)
  h0+s*(h1+s*(h2+s*(h3+s*h4)))

def moment (z x l : ℝ) : ℝ × ℝ :=
  let s := 1-z
  let y := 1/l
  let c1 := polynomial y 0.81096 1.7888 (-37.578) 92.284
  let c2 := polynomial y 1.0205 (-19.341) 151.26 (-463.50)
  let c3 := polynomial y (-1.9057) 22.845 (-228.14) 973.92
  let c4 := polynomial y 1.0885 (-6.1962) 106.98 (-677.64)
  let e := z * polynomial z c1 c2 c3 c4
  let de := polynomial z c1 (2*c2) (3*c3) (4*c4)
  let i := -(x^(3-l) - 1) / (l-3)
  let j := -(x^(4-l) * (l-3) - x^(3-l) * (l-4) - 1) / ((l-3)*(l-4))
  let a := -(1 - e/2) / ((1-e)^3 * (l-3))
  let b := ((1-z/2)*i - z*(z+1)*4.5*j)
  let da := -(2.5-e)*de / ((l-3)*(1-e)^4)
  let db := ((2.5-z)*i - 4.5*(1+4*z+z^2)*j)
  let v := x^l
  (v*(s^3*a + b), v*(s^4*da + db))

def bulk (s m u a C zBar khs pref b1 b2 : ℝ) : ℝ :=
  let f1 := fit a 7.5365557 (-37.60463) 71.745953 (-46.83552) (-2.467982) (-0.50272) 8.0956883
  let f2 := fit a (-359.44) 1825.6 (-3168.0) 1884.2 (-0.82376) (-3.1935) 3.709
  let f3 := fit a 1550.9 (-5070.1) 6534.6 (-3288.7) (-2.7171) 2.0883 0.0
  let f4 := fit a (-1.19932) 9.063632 (-17.9482) 11.34027 20.52142 (-56.6377) 40.53683
  let f5 := fit a (-1911.28) 21390.175 (-51320.7) 37064.54 1103.742 (-3264.61) 2556.181
  let f6 := fit a 9236.9 (-129430.0) 357230.0 (-315530.0) 1390.2 (-4518.2) 4241.6
  let chi := zBar*f1 + zBar^5*f2 + zBar^8*f3
  m * (pref*u*b1 + pref*u^2*C*khs*b2*(1+chi)/2 -
    s^3*zBar*f4*Real.exp (zBar*(zBar*f6 + f5))*u^3)

def pieces (m x u a r z : ℝ) : ℝ × ℝ × ℝ :=
  let s := 1-z
  let C := prefactor r a
  let α := C*(1/(a-3)-1/(r-3))
  let w := z*x^3
  let aa := moment z x a
  let rr := moment z x r
  let aa2 := moment z x (2*a)
  let ar := moment z x (a+r)
  let rr2 := moment z x (2*r)
  let b1 := aa.1-rr.1
  let db1 := aa.2-rr.2
  let b2 := aa2.1-2*ar.1+rr2.1
  let db2 := aa2.2-2*ar.2+rr2.2
  let k := hsFactor z
  let g1 := C*(3*(s*b1+z*db1) - s*(aa.1*a-rr.1*r))
  let g2 := C^2*(3/2*(k*(s*b2)+z*(hsSlope z*(s*b2)+k*db2)) -
    s*(rr2.1*r-ar.1*(a+r)+aa2.1*a)*k)
  let f := Real.exp (20*(0.57-α))
  let gamma := w*(Real.exp u-1)*10*(1-(f-1)/(f+1))*Real.exp (-w*6.7-w^2*8)
  let N := u*g1+u^2*g2*(1+gamma)
  let B := m*((4*z-3*z^2)*s)+bulk s m u α C w k (12*z*C) b1 b2
  (B,cap s (x-1),N)

theorem cap_eq (z x : ℝ) : cap (1-z) (x-1) = Chain.poly z x := by
  unfold cap Chain.poly
  ring

theorem moment_eq (x l z : ℝ) (hs : 1-z ≠ 0) :
    moment z x l = ((1-z)^3*(Mie.integral z x l).1,(1-z)^4*(Mie.integral z x l).2) := by
  have aux (a b k s : ℝ) (n : ℕ) (h : s ≠ 0) :
      k*(s^n*a+b) = s^n*(k*(a+b/s^n)) := by field_simp
  unfold moment Mie.integral
  dsimp only
  exact Prod.ext (aux _ _ _ _ 3 hs) (aux _ _ _ _ 4 hs)

theorem bulk_eq (s m u a C w k p b t : ℝ) :
    bulk s m u a C w k p (s^3*b) (s^3*t) =
      s^3*Mie.dispersion m u a C w k p b t := by
  have aux (x y e : ℝ) :
      m*(p*u*(s^3*b)+p*u^2*C*k*(s^3*t)*x/2 - s^3*w*y*e*u^3) =
      s^3*(m*(p*u*b+p*u^2*C*k*t*x/2-w*y*e*u^3)) := by ring
  unfold bulk Mie.dispersion
  dsimp only
  exact aux _ _ _

def base (m x u a r z : ℝ) :=
  let C := Mie.prefactor r a
  let α := C*(1/(a-3)-1/(r-3))
  let b := (Mie.integral z x a).1 - (Mie.integral z x r).1
  let t := (Mie.integral z x (2*a)).1 - 2*(Mie.integral z x (a+r)).1 +
      (Mie.integral z x (2*r)).1
  PC.spheres m z + Mie.dispersion m u α C (z*x^3) (Mie.hsFactor z) (12*z*C) b t

set_option maxHeartbeats 1400000 in
theorem pieces_eq (m x u a r z : ℝ) (hs : 1-z ≠ 0) :
    pieces m x u a r z =
      ((1-z)^3*base m x u a r z, Chain.poly z x,
       (1-z)^4*Chain.numerator x a r u (fun t => t*x^3) z) := by
  have h1 (v a b : ℝ) : v*a-v*b = v*(a-b) := by ring
  have h2 (v a b c : ℝ) : v*a-2*(v*b)+v*c = v*(a-2*b+c) := by ring
  have hh : m*((4*z-3*z^2)*(1-z)) = (1-z)^3 * PC.spheres m z := by
    unfold PC.spheres
    field_simp
  unfold pieces
  dsimp only
  simp only [fun l => moment_eq x l z hs,cap_eq,hh]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · dsimp only
    rw [h1,h2,bulk_eq,← mul_add]
    rfl
  · unfold Chain.numerator
    dsimp only
    ring

def reconstruct (m : ℝ) (b p n : ℝ → ℝ) (z : ℝ) :=
  let s := 1-z
  let l := -Real.log s + p z / s^3
  b z / s^3 + (1-m)*(l + (n z / s^4)/Real.exp l)

def parts (f : Fluid) (d z : ℝ) :=
  pieces f.m ((f.bh.σ:ℝ)/d) ((f.bh.e:ℝ)/f.bh.T) ((6:ℚ):ℝ) f.bh.p z
def B (f : Fluid) (d z : ℝ) := (parts f d z).1
def P (f : Fluid) (d z : ℝ) := (parts f d z).2.1
def N (f : Fluid) (d z : ℝ) := (parts f d z).2.2
def k (f : Fluid) (d : ℝ) := Edge.scale f.m d

set_option maxHeartbeats 1600000 in
theorem residual (f : Fluid) (he : f.energy = 0) {d z : ℝ} (hd : 0 < d)
    (hk : 0 < k f d) (hz : z < 1) :
    f.residual d (z / k f d) =
      reconstruct f.m (B f d) (P f d) (N f d) z + association (0:ℝ) := by
  let m := (f.m:ℝ)
  let σ := (f.bh.σ:ℝ)
  let r := (f.bh.p:ℝ)
  let a := ((6:ℚ):ℝ)
  let ρ := z / k f d * numberScale
  have hp : PC.packing Real.pi m ρ d = z := Edge.packed m d z hk
  have hw : PC.packing Real.pi m ρ σ = z*(σ/d)^3 := by
    calc
      _ = PC.packing Real.pi m ρ d * (σ/d)^3 := by unfold PC.packing; field_simp
      _ = _ := by rw [hp]
  have ht : ρ*m*d^3*2*Real.pi*Mie.prefactor r a = 12*z*Mie.prefactor r a := by
    rw [← hp]
    unfold PC.packing
    ring
  have h := Chain.decomposition m σ f.bh.e r a 0 f.radius f.bh.T (z / k f d) d hd.ne'
  dsimp only at h
  unfold ρ at hp hw ht
  rw [hp,hw,ht] at h
  have hs := (sub_pos.mpr hz).ne'
  have hl := Chain.split_contact (1-z) (σ/d)
  rw [sub_sub_cancel] at hl
  unfold Fluid.residual
  rw [he,Rat.cast_zero,h]
  unfold reconstruct B P N parts
  simp only [pieces_eq _ _ _ _ _ _ hs, mul_div_cancel_left₀ _ (pow_ne_zero _ hs),
    Chain.chain,hl,beq_self_eq_true,ite_true]
  unfold base
  dsimp only
  rw [add_right_comm (PC.spheres _ _) ( _ * _ )]

def goal (f : Fluid) (d : ℝ) := k f d * ((101325:ℝ)/f.rt)

def A (m q z b p db dp : ℝ) :=
  let s := 1-z
  let h := s*s*s + (3*p+s*dp)
  (z-q)*(s*s*s)*s + z*z*((3*b+s*db)+(1-m)*h)
def G (m z p n dp dn : ℝ) :=
  let s := 1-z
  let h := s*s*s + (3*p+s*dp)
  z*z*(1-m)*((s*s*s)*(4*n+s*dn)-n*h)
def W (z p : ℝ) := ((1-z)*(1-z)*(1-z))*Real.exp (p/((1-z)*(1-z)*(1-z)))
def score (m q z b p n db dp dn : ℝ) :=
  W z p * A m q z b p db dp + G m z p n dp dn
def Y (f : Fluid) (d z : ℝ) :=
  score f.m (goal f d) z (B f d z) (P f d z) (N f d z)
    (deriv (B f d) z) (deriv (P f d) z) (deriv (N f d) z)

/-- Derivative of the reconstructed residual with respect to packing. -/
def rate (m z b p n db dp dn : ℝ) :=
  let s := 1-z
  let h := s*s*s + (3*p+s*dp)
  (3*b+s*db+(1-m)*h)/s^4 +
    (1-m)*((s*s*s)*(4*n+s*dn)-n*h)/(s^4*W z p)

private theorem deriv_div {f : ℝ → ℝ} {z v : ℝ} (h : HasDerivAt f v z)
    (hz : z < 1) (j : ℕ) :
    HasDerivAt (fun t => f t/(1-t)^j)
      (((j:ℝ)*f z+(1-z)*v)/(1-z)^(j+1)) z := by
  have hs := (sub_pos.mpr hz).ne'
  have h₀ := (hasDerivAt_id' z).const_sub 1
  cases j with
  | zero => simpa [hs] using h
  | succ j =>
    convert h.fun_div (h₀.pow (j+1)) (pow_ne_zero _ hs) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]
    field_simp
    ring

private theorem deriv_l {p : ℝ → ℝ} {z v : ℝ} (hp : HasDerivAt p v z)
    (hz : z < 1) :
    HasDerivAt (fun t => -Real.log (1-t) + p t/(1-t)^3)
      (((1-z)*(1-z)*(1-z)+(3*p z+(1-z)*v))/(1-z)^4) z := by
  have hs := (sub_pos.mpr hz).ne'
  convert (((hasDerivAt_id' z).const_sub 1).log hs).neg.fun_add (deriv_div hp hz 3) using 1
  push_cast
  field_simp

set_option maxHeartbeats 1200000 in
theorem deriv_reconstruct {b p n : ℝ → ℝ} {z db dp dn : ℝ} (m : ℝ) (hz : z < 1)
    (hb : HasDerivAt b db z) (hp : HasDerivAt p dp z) (hn : HasDerivAt n dn z) :
    HasDerivAt (reconstruct m b p n) (rate m z (b z) (p z) (n z) db dp dn) z := by
  have hs := sub_pos.mpr hz
  have l := deriv_l hp hz
  have h := (deriv_div hb hz 3).fun_add
    ((l.fun_add ((deriv_div hn hz 4).fun_div l.exp (Real.exp_pos _).ne')).const_mul (1-m))
  have e : Real.exp (-Real.log (1-z)+p z/(1-z)^3) =
      (1-z)⁻¹ * Real.exp (p z/(1-z)^3) := by rw [Real.exp_add,Real.exp_neg,Real.exp_log hs]
  convert h using 1
  · rfl
  · unfold rate W
    dsimp only
    rw [e,show (1-z)*(1-z)*(1-z) = (1-z)^3 by ring]
    push_cast
    field_simp
    ring

private theorem alg (m z b p n db dp dn k T : ℝ) (hz : z < 1)
    (hk : 0 < k) (ht : 0 < T) :
    score m (k*(101325/T)) z b p n db dp dn =
      W z p * (1-z)^4 * k / T *
      (z/k*T*(1+z/k*(rate m z b p n db dp dn*k))-101325) := by
  have hs := sub_pos.mpr hz
  have hw : 0 < W z p := by unfold W; positivity
  unfold score A G rate
  dsimp only
  field_simp
  ring

/-- No roots are lost or introduced by the positive multiplier. -/
theorem criterion (f : Fluid) (he : f.energy = 0) {d z : ℝ} (hd : 0 < d)
    (hk : 0 < k f d) (ht : 0 < (f.rt:ℝ)) (hz : z < 1)
    (hb : DifferentiableAt ℝ (B f d) z) (hp : DifferentiableAt ℝ (P f d) z)
    (hn : DifferentiableAt ℝ (N f d) z) :
    Y f d z = 0 ↔ f.P d (z/k f d) = 101325 := by
  let c := z/k f d
  have h0 : c*k f d = z := div_mul_cancel₀ _ hk.ne'
  have h1 := (hasDerivAt_id' c).mul_const (k f d)
  rw [one_mul] at h1
  have h2 := deriv_reconstruct (f.m:ℝ) hz hb.hasDerivAt hp.hasDerivAt hn.hasDerivAt
  have h3 := h2.comp_of_eq c h1 h0.symm
  have h4 := h3.add_const (association (0:ℝ))
  have dr := h4.congr_of_eventuallyEq (f₁:=f.residual d) (by
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hz))] with y hy
    have hv := residual f he hd hk (z:=y*k f d) hy
    rw [mul_div_cancel_right₀ _ hk.ne'] at hv
    exact hv)
  change Y f d z = 0 ↔ c * (f.rt:ℝ) * (1+c*deriv (f.residual d) c) = 101325
  rw [dr.deriv]
  unfold Y goal
  rw [alg _ _ _ _ _ _ _ _ _ _ hz hk ht]
  have hw : 0 < W z (P f d z) := by unfold W; have := sub_pos.mpr hz; positivity
  rw [mul_eq_zero, or_iff_right (by have := sub_pos.mpr hz; positivity),sub_eq_zero]

end

noncomputable section
namespace Exact
/- Mixed derivative formulas indexed by the three real coefficients. -/
open Check
variable {U : Inputs}
local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg
private def k5 (U : Inputs) := V.literal U 5 (x := 5) (by norm_num)
private def k6 (U : Inputs) := V.literal U 6 (x := 6) (by norm_num)
private def k3 (U : Inputs) := V.literal U 3 (x := 3) (by norm_num)
private def k8 (U : Inputs) := V.literal U 8 (x := 8) (by norm_num)
private def k21 (U : Inputs) := V.literal U 21 (x := 21) (by norm_num)
private def k4 (U : Inputs) := V.literal U 4 (x := 4) (by norm_num)
private def k23 (U : Inputs) := V.literal U 23 (x := 23) (by norm_num)
private def k9 (U : Inputs) := V.literal U 9 (x := 9) (by norm_num)
private def k2 (U : Inputs) := V.literal U 2 (x := 2) (by norm_num)
private def k15 (U : Inputs) := V.literal U 15 (x := 15) (by norm_num)
private def k13 (U : Inputs) := V.literal U 13 (x := 13) (by norm_num)
private def k1 (U : Inputs) := V.literal U 1 (x := 1) (by norm_num)
private def k0_81096 (U : Inputs) := V.literal U 0.81096 (x := 0.81096) (by norm_num)
private def k1_7888 (U : Inputs) := V.literal U 1.7888 (x := 1.7888) (by norm_num)
private def k37_578 (U : Inputs) := V.literal U 37.578 (x := 37.578) (by norm_num)
private def k92_284 (U : Inputs) := V.literal U 92.284 (x := 92.284) (by norm_num)
private def k1_0205 (U : Inputs) := V.literal U 1.0205 (x := 1.0205) (by norm_num)
private def k19_341 (U : Inputs) := V.literal U 19.341 (x := 19.341) (by norm_num)
private def k151_26 (U : Inputs) := V.literal U 151.26 (x := 151.26) (by norm_num)
private def k463_50 (U : Inputs) := V.literal U 463.50 (x := 463.50) (by norm_num)
private def k1_9057 (U : Inputs) := V.literal U 1.9057 (x := 1.9057) (by norm_num)
private def k22_845 (U : Inputs) := V.literal U 22.845 (x := 22.845) (by norm_num)
private def k228_14 (U : Inputs) := V.literal U 228.14 (x := 228.14) (by norm_num)
private def k973_92 (U : Inputs) := V.literal U 973.92 (x := 973.92) (by norm_num)
private def k1_0885 (U : Inputs) := V.literal U 1.0885 (x := 1.0885) (by norm_num)
private def k6_1962 (U : Inputs) := V.literal U 6.1962 (x := 6.1962) (by norm_num)
private def k106_98 (U : Inputs) := V.literal U 106.98 (x := 106.98) (by norm_num)
private def k677_64 (U : Inputs) := V.literal U 677.64 (x := 677.64) (by norm_num)
private def k4_5 (U : Inputs) := V.literal U 4.5 (x := 4.5) (by norm_num)
private def k2_5 (U : Inputs) := V.literal U 2.5 (x := 2.5) (by norm_num)
private def k7_5365557 (U : Inputs) := V.literal U 7.5365557 (x := 7.5365557) (by norm_num)
private def k37_60463 (U : Inputs) := V.literal U 37.60463 (x := 37.60463) (by norm_num)
private def k71_745953 (U : Inputs) := V.literal U 71.745953 (x := 71.745953) (by norm_num)
private def k46_83552 (U : Inputs) := V.literal U 46.83552 (x := 46.83552) (by norm_num)
private def k2_467982 (U : Inputs) := V.literal U 2.467982 (x := 2.467982) (by norm_num)
private def k0_50272 (U : Inputs) := V.literal U 0.50272 (x := 0.50272) (by norm_num)
private def k8_0956883 (U : Inputs) := V.literal U 8.0956883 (x := 8.0956883) (by norm_num)
private def k359_44 (U : Inputs) := V.literal U 359.44 (x := 359.44) (by norm_num)
private def k1825_6 (U : Inputs) := V.literal U 1825.6 (x := 1825.6) (by norm_num)
private def k3168_0 (U : Inputs) := V.literal U 3168.0 (x := 3168.0) (by norm_num)
private def k1884_2 (U : Inputs) := V.literal U 1884.2 (x := 1884.2) (by norm_num)
private def k0_82376 (U : Inputs) := V.literal U 0.82376 (x := 0.82376) (by norm_num)
private def k3_1935 (U : Inputs) := V.literal U 3.1935 (x := 3.1935) (by norm_num)
private def k3_709 (U : Inputs) := V.literal U 3.709 (x := 3.709) (by norm_num)
private def k1550_9 (U : Inputs) := V.literal U 1550.9 (x := 1550.9) (by norm_num)
private def k5070_1 (U : Inputs) := V.literal U 5070.1 (x := 5070.1) (by norm_num)
private def k6534_6 (U : Inputs) := V.literal U 6534.6 (x := 6534.6) (by norm_num)
private def k3288_7 (U : Inputs) := V.literal U 3288.7 (x := 3288.7) (by norm_num)
private def k2_7171 (U : Inputs) := V.literal U 2.7171 (x := 2.7171) (by norm_num)
private def k2_0883 (U : Inputs) := V.literal U 2.0883 (x := 2.0883) (by norm_num)
private def k0_0 (U : Inputs) := V.literal U 0.0 (x := 0.0) (by norm_num)
private def k1_19932 (U : Inputs) := V.literal U 1.19932 (x := 1.19932) (by norm_num)
private def k9_063632 (U : Inputs) := V.literal U 9.063632 (x := 9.063632) (by norm_num)
private def k17_9482 (U : Inputs) := V.literal U 17.9482 (x := 17.9482) (by norm_num)
private def k11_34027 (U : Inputs) := V.literal U 11.34027 (x := 11.34027) (by norm_num)
private def k20_52142 (U : Inputs) := V.literal U 20.52142 (x := 20.52142) (by norm_num)
private def k56_6377 (U : Inputs) := V.literal U 56.6377 (x := 56.6377) (by norm_num)
private def k40_53683 (U : Inputs) := V.literal U 40.53683 (x := 40.53683) (by norm_num)
private def k1911_28 (U : Inputs) := V.literal U 1911.28 (x := 1911.28) (by norm_num)
private def k21390_175 (U : Inputs) := V.literal U 21390.175 (x := 21390.175) (by norm_num)
private def k51320_7 (U : Inputs) := V.literal U 51320.7 (x := 51320.7) (by norm_num)
private def k37064_54 (U : Inputs) := V.literal U 37064.54 (x := 37064.54) (by norm_num)
private def k1103_742 (U : Inputs) := V.literal U 1103.742 (x := 1103.742) (by norm_num)
private def k3264_61 (U : Inputs) := V.literal U 3264.61 (x := 3264.61) (by norm_num)
private def k2556_181 (U : Inputs) := V.literal U 2556.181 (x := 2556.181) (by norm_num)
private def k9236_9 (U : Inputs) := V.literal U 9236.9 (x := 9236.9) (by norm_num)
private def k129430_0 (U : Inputs) := V.literal U 129430.0 (x := 129430.0) (by norm_num)
private def k357230_0 (U : Inputs) := V.literal U 357230.0 (x := 357230.0) (by norm_num)
private def k315530_0 (U : Inputs) := V.literal U 315530.0 (x := 315530.0) (by norm_num)
private def k1390_2 (U : Inputs) := V.literal U 1390.2 (x := 1390.2) (by norm_num)
private def k4518_2 (U : Inputs) := V.literal U 4518.2 (x := 4518.2) (by norm_num)
private def k4241_6 (U : Inputs) := V.literal U 4241.6 (x := 4241.6) (by norm_num)
private def k20 (U : Inputs) := V.literal U 20 (x := 20) (by norm_num)
private def k0_57 (U : Inputs) := V.literal U 0.57 (x := 0.57) (by norm_num)
private def k10 (U : Inputs) := V.literal U 10 (x := 10) (by norm_num)
private def k6_7 (U : Inputs) := V.literal U 6.7 (x := 6.7) (by norm_num)
private def k12 (U : Inputs) := V.literal U 12 (x := 12) (by norm_num)

def cap {v0 v1 : F} (s : V U v0) (w : V U v1) :
    V U (fun d t => cap (v0 d t) (v1 d t)) :=
  let h0 := (k5 U) /ᵥ₁ (k6 U) *ᵥ₁ w ^ᵥ₁ 2 *ᵥ₁ (w +ᵥ₁ (k3 U))
  let h1 := -ᵥ₁ (k3 U) /ᵥ₁ (k8 U) +ᵥ₁ w *ᵥ₁ ( -ᵥ₁ (k21 U) /ᵥ₁ (k4 U) +ᵥ₁ w *ᵥ₁ ( -ᵥ₁ (k23 U) /ᵥ₁ (k8 U) -ᵥ₁ (k5 U) /ᵥ₁ (k6 U) *ᵥ₁ w))
  let h2 := (k9 U) /ᵥ₁ (k4 U) +ᵥ₁ w *ᵥ₁ ((k6 U) +ᵥ₁ w *ᵥ₁ ( -ᵥ₁ (k3 U) /ᵥ₁ (k4 U) -ᵥ₁ w /ᵥ₁ (k2 U)))
  let h3 := -ᵥ₁ (k15 U) /ᵥ₁ (k8 U) +ᵥ₁ w *ᵥ₁ ( -ᵥ₁ (k3 U) /ᵥ₁ (k4 U) +ᵥ₁ w *ᵥ₁ ((k13 U) /ᵥ₁ (k8 U) +ᵥ₁ (k2 U) /ᵥ₁ (k3 U) *ᵥ₁ w))
  let h4 := -ᵥ₁ (w ^ᵥ₁ 2) *ᵥ₁ ((k1 U) /ᵥ₁ (k2 U) +ᵥ₁ w /ᵥ₁ (k6 U))
  h0 +ᵥ₁ s *ᵥ₁ (h1 +ᵥ₁ s *ᵥ₁ (h2 +ᵥ₁ s *ᵥ₁ (h3 +ᵥ₁ s *ᵥ₁ h4)))

def moment {v0 v1 v2 : F} (z : V U v0) (x : V U v1) (l : V U v2) :
    V U (fun d t => (moment (v0 d t) (v1 d t) (v2 d t)).1) ×
    V U (fun d t => (moment (v0 d t) (v1 d t) (v2 d t)).2) :=
  let s := (k1 U) -ᵥ₁ z
  let y := (k1 U) /ᵥ₁ l
  let c1 := polynomial y (k0_81096 U) (k1_7888 U) ( -ᵥ₁ (k37_578 U)) (k92_284 U)
  let c2 := polynomial y (k1_0205 U) ( -ᵥ₁ (k19_341 U)) (k151_26 U) ( -ᵥ₁ (k463_50 U))
  let c3 := polynomial y ( -ᵥ₁ (k1_9057 U)) (k22_845 U) ( -ᵥ₁ (k228_14 U)) (k973_92 U)
  let c4 := polynomial y (k1_0885 U) ( -ᵥ₁ (k6_1962 U)) (k106_98 U) ( -ᵥ₁ (k677_64 U))
  let e := z *ᵥ₁ polynomial z c1 c2 c3 c4
  let de := polynomial z c1 ((k2 U) *ᵥ₁ c2) ((k3 U) *ᵥ₁ c3) ((k4 U) *ᵥ₁ c4)
  let i := -ᵥ₁ (V.rp x ((k3 U) -ᵥ₁ l) -ᵥ₁ (k1 U)) /ᵥ₁ (l -ᵥ₁ (k3 U))
  let j := -ᵥ₁ (V.rp x ((k4 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k3 U)) -ᵥ₁ V.rp x ((k3 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k4 U)) -ᵥ₁ (k1 U)) /ᵥ₁ ((l -ᵥ₁ (k3 U)) *ᵥ₁ (l -ᵥ₁ (k4 U)))
  let a := -ᵥ₁ ((k1 U) -ᵥ₁ e /ᵥ₁ (k2 U)) /ᵥ₁ (((k1 U) -ᵥ₁ e) ^ᵥ₁ 3 *ᵥ₁ (l -ᵥ₁ (k3 U)))
  let b := (((k1 U) -ᵥ₁ z /ᵥ₁ (k2 U)) *ᵥ₁ i -ᵥ₁ z *ᵥ₁ (z +ᵥ₁ (k1 U)) *ᵥ₁ (k4_5 U) *ᵥ₁ j)
  let da := -ᵥ₁ ((k2_5 U) -ᵥ₁ e) *ᵥ₁ de /ᵥ₁ ((l -ᵥ₁ (k3 U)) *ᵥ₁ ((k1 U) -ᵥ₁ e) ^ᵥ₁ 4)
  let db := (((k2_5 U) -ᵥ₁ z) *ᵥ₁ i -ᵥ₁ (k4_5 U) *ᵥ₁ ((k1 U) +ᵥ₁ (k4 U) *ᵥ₁ z +ᵥ₁ z ^ᵥ₁ 2) *ᵥ₁ j)
  let v := V.rp x l
  (v *ᵥ₁ (s ^ᵥ₁ 3 *ᵥ₁ a +ᵥ₁ b), v *ᵥ₁ (s ^ᵥ₁ 4 *ᵥ₁ da +ᵥ₁ db))

def bulk {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : F} (s : V U v0) (m : V U v1) (u : V U v2) (a : V U v3) (C : V U v4) (zBar : V U v5) (khs : V U v6) (pref : V U v7) (b1 : V U v8) (b2 : V U v9) :
    V U (fun d t => bulk (v0 d t) (v1 d t) (v2 d t) (v3 d t) (v4 d t) (v5 d t) (v6 d t) (v7 d t) (v8 d t) (v9 d t)) :=
  let f1 := fit a (k7_5365557 U) ( -ᵥ₁ (k37_60463 U)) (k71_745953 U) ( -ᵥ₁ (k46_83552 U)) ( -ᵥ₁ (k2_467982 U)) ( -ᵥ₁ (k0_50272 U)) (k8_0956883 U)
  let f2 := fit a ( -ᵥ₁ (k359_44 U)) (k1825_6 U) ( -ᵥ₁ (k3168_0 U)) (k1884_2 U) ( -ᵥ₁ (k0_82376 U)) ( -ᵥ₁ (k3_1935 U)) (k3_709 U)
  let f3 := fit a (k1550_9 U) ( -ᵥ₁ (k5070_1 U)) (k6534_6 U) ( -ᵥ₁ (k3288_7 U)) ( -ᵥ₁ (k2_7171 U)) (k2_0883 U) (k0_0 U)
  let f4 := fit a ( -ᵥ₁ (k1_19932 U)) (k9_063632 U) ( -ᵥ₁ (k17_9482 U)) (k11_34027 U) (k20_52142 U) ( -ᵥ₁ (k56_6377 U)) (k40_53683 U)
  let f5 := fit a ( -ᵥ₁ (k1911_28 U)) (k21390_175 U) ( -ᵥ₁ (k51320_7 U)) (k37064_54 U) (k1103_742 U) ( -ᵥ₁ (k3264_61 U)) (k2556_181 U)
  let f6 := fit a (k9236_9 U) ( -ᵥ₁ (k129430_0 U)) (k357230_0 U) ( -ᵥ₁ (k315530_0 U)) (k1390_2 U) ( -ᵥ₁ (k4518_2 U)) (k4241_6 U)
  let chi := zBar *ᵥ₁ f1 +ᵥ₁ zBar ^ᵥ₁ 5 *ᵥ₁ f2 +ᵥ₁ zBar ^ᵥ₁ 8 *ᵥ₁ f3
  m *ᵥ₁ (pref *ᵥ₁ u *ᵥ₁ b1 +ᵥ₁ pref *ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ C *ᵥ₁ khs *ᵥ₁ b2 *ᵥ₁ ((k1 U) +ᵥ₁ chi) /ᵥ₁ (k2 U) -ᵥ₁
    s ^ᵥ₁ 3 *ᵥ₁ zBar *ᵥ₁ f4 *ᵥ₁ V.ex (zBar *ᵥ₁ (zBar *ᵥ₁ f6 +ᵥ₁ f5)) *ᵥ₁ u ^ᵥ₁ 3)

def pieces {v0 v1 v2 v3 v4 v5 : F} (m : V U v0) (x : V U v1) (u : V U v2) (a : V U v3) (r : V U v4) (z : V U v5) :
    V U (fun d t => (pieces (v0 d t) (v1 d t) (v2 d t) (v3 d t) (v4 d t) (v5 d t)).1) ×
    V U (fun d t => (pieces (v0 d t) (v1 d t) (v2 d t) (v3 d t) (v4 d t) (v5 d t)).2.1) ×
    V U (fun d t => (pieces (v0 d t) (v1 d t) (v2 d t) (v3 d t) (v4 d t) (v5 d t)).2.2) :=
  let s := (k1 U) -ᵥ₁ z
  let C := prefactor r a
  let α := C *ᵥ₁ ((k1 U) /ᵥ₁ (a -ᵥ₁ (k3 U)) -ᵥ₁ (k1 U) /ᵥ₁ (r -ᵥ₁ (k3 U)))
  let w := z *ᵥ₁ x ^ᵥ₁ 3
  let aa := moment z x a
  let rr := moment z x r
  let aa2 := moment z x ((k2 U) *ᵥ₁ a)
  let ar := moment z x (a +ᵥ₁ r)
  let rr2 := moment z x ((k2 U) *ᵥ₁ r)
  let b1 := aa.1 -ᵥ₁ rr.1
  let db1 := aa.2 -ᵥ₁ rr.2
  let b2 := aa2.1 -ᵥ₁ (k2 U) *ᵥ₁ ar.1 +ᵥ₁ rr2.1
  let db2 := aa2.2 -ᵥ₁ (k2 U) *ᵥ₁ ar.2 +ᵥ₁ rr2.2
  let k := hsFactor z
  let g1 := C *ᵥ₁ ((k3 U) *ᵥ₁ (s *ᵥ₁ b1 +ᵥ₁ z *ᵥ₁ db1) -ᵥ₁ s *ᵥ₁ (aa.1 *ᵥ₁ a -ᵥ₁ rr.1 *ᵥ₁ r))
  let g2 := C ^ᵥ₁ 2 *ᵥ₁ ((k3 U) /ᵥ₁ (k2 U) *ᵥ₁ (k *ᵥ₁ (s *ᵥ₁ b2) +ᵥ₁ z *ᵥ₁ (hsSlope z *ᵥ₁ (s *ᵥ₁ b2) +ᵥ₁ k *ᵥ₁ db2)) -ᵥ₁
    s *ᵥ₁ (rr2.1 *ᵥ₁ r -ᵥ₁ ar.1 *ᵥ₁ (a +ᵥ₁ r) +ᵥ₁ aa2.1 *ᵥ₁ a) *ᵥ₁ k)
  let f := V.ex ((k20 U) *ᵥ₁ ((k0_57 U) -ᵥ₁ α))
  let gamma := w *ᵥ₁ (V.ex u -ᵥ₁ (k1 U)) *ᵥ₁ (k10 U) *ᵥ₁ ((k1 U) -ᵥ₁ (f -ᵥ₁ (k1 U)) /ᵥ₁ (f +ᵥ₁ (k1 U))) *ᵥ₁ V.ex ( -ᵥ₁ w *ᵥ₁ (k6_7 U) -ᵥ₁ w ^ᵥ₁ 2 *ᵥ₁ (k8 U))
  let N := u *ᵥ₁ g1 +ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ g2 *ᵥ₁ ((k1 U) +ᵥ₁ gamma)
  let B := m *ᵥ₁ (((k4 U) *ᵥ₁ z -ᵥ₁ (k3 U) *ᵥ₁ z ^ᵥ₁ 2) *ᵥ₁ s) +ᵥ₁ bulk s m u α C w k ((k12 U) *ᵥ₁ z *ᵥ₁ C) b1 b2
  (B,cap s (x -ᵥ₁ (k1 U)),N)

end Exact
end

section
namespace Num
/- Computational version. read_eq checks all components and guards. -/
open Raw
local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg

@[inline] def cap (s : Raw) (w : Raw) :
    Raw :=
  let h0 := (q 5) /ᵥ₂ (q 6) *ᵥ₂ w ^ᵥ₂ 2 *ᵥ₂ (w +ᵥ₂ (q 3))
  let h1 := -ᵥ₂ (q 3) /ᵥ₂ (q 8) +ᵥ₂ w *ᵥ₂ ( -ᵥ₂ (q 21) /ᵥ₂ (q 4) +ᵥ₂ w *ᵥ₂ ( -ᵥ₂ (q 23) /ᵥ₂ (q 8) -ᵥ₂ (q 5) /ᵥ₂ (q 6) *ᵥ₂ w))
  let h2 := (q 9) /ᵥ₂ (q 4) +ᵥ₂ w *ᵥ₂ ((q 6) +ᵥ₂ w *ᵥ₂ ( -ᵥ₂ (q 3) /ᵥ₂ (q 4) -ᵥ₂ w /ᵥ₂ (q 2)))
  let h3 := -ᵥ₂ (q 15) /ᵥ₂ (q 8) +ᵥ₂ w *ᵥ₂ ( -ᵥ₂ (q 3) /ᵥ₂ (q 4) +ᵥ₂ w *ᵥ₂ ((q 13) /ᵥ₂ (q 8) +ᵥ₂ (q 2) /ᵥ₂ (q 3) *ᵥ₂ w))
  let h4 := -ᵥ₂ (w ^ᵥ₂ 2) *ᵥ₂ ((q 1) /ᵥ₂ (q 2) +ᵥ₂ w /ᵥ₂ (q 6))
  h0 +ᵥ₂ s *ᵥ₂ (h1 +ᵥ₂ s *ᵥ₂ (h2 +ᵥ₂ s *ᵥ₂ (h3 +ᵥ₂ s *ᵥ₂ h4)))

@[inline] def moment (z : Raw) (x : Raw) (l : Raw) :
    Raw × Raw :=
  let s := (q 1) -ᵥ₂ z
  let y := (q 1) /ᵥ₂ l
  let c1 := polynomial y (q 0.81096) (q 1.7888) ( -ᵥ₂ (q 37.578)) (q 92.284)
  let c2 := polynomial y (q 1.0205) ( -ᵥ₂ (q 19.341)) (q 151.26) ( -ᵥ₂ (q 463.50))
  let c3 := polynomial y ( -ᵥ₂ (q 1.9057)) (q 22.845) ( -ᵥ₂ (q 228.14)) (q 973.92)
  let c4 := polynomial y (q 1.0885) ( -ᵥ₂ (q 6.1962)) (q 106.98) ( -ᵥ₂ (q 677.64))
  let e := z *ᵥ₂ polynomial z c1 c2 c3 c4
  let de := polynomial z c1 ((q 2) *ᵥ₂ c2) ((q 3) *ᵥ₂ c3) ((q 4) *ᵥ₂ c4)
  let i := -ᵥ₂ (Raw.rp x ((q 3) -ᵥ₂ l) -ᵥ₂ (q 1)) /ᵥ₂ (l -ᵥ₂ (q 3))
  let j := -ᵥ₂ (Raw.rp x ((q 4) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 3)) -ᵥ₂ Raw.rp x ((q 3) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 4)) -ᵥ₂ (q 1)) /ᵥ₂ ((l -ᵥ₂ (q 3)) *ᵥ₂ (l -ᵥ₂ (q 4)))
  let a := -ᵥ₂ ((q 1) -ᵥ₂ e /ᵥ₂ (q 2)) /ᵥ₂ (((q 1) -ᵥ₂ e) ^ᵥ₂ 3 *ᵥ₂ (l -ᵥ₂ (q 3)))
  let b := (((q 1) -ᵥ₂ z /ᵥ₂ (q 2)) *ᵥ₂ i -ᵥ₂ z *ᵥ₂ (z +ᵥ₂ (q 1)) *ᵥ₂ (q 4.5) *ᵥ₂ j)
  let da := -ᵥ₂ ((q 2.5) -ᵥ₂ e) *ᵥ₂ de /ᵥ₂ ((l -ᵥ₂ (q 3)) *ᵥ₂ ((q 1) -ᵥ₂ e) ^ᵥ₂ 4)
  let db := (((q 2.5) -ᵥ₂ z) *ᵥ₂ i -ᵥ₂ (q 4.5) *ᵥ₂ ((q 1) +ᵥ₂ (q 4) *ᵥ₂ z +ᵥ₂ z ^ᵥ₂ 2) *ᵥ₂ j)
  let v := Raw.rp x l
  (v *ᵥ₂ (s ^ᵥ₂ 3 *ᵥ₂ a +ᵥ₂ b), v *ᵥ₂ (s ^ᵥ₂ 4 *ᵥ₂ da +ᵥ₂ db))

@[inline] def bulk (s : Raw) (m : Raw) (u : Raw) (a : Raw) (C : Raw) (zBar : Raw) (khs : Raw) (pref : Raw) (b1 : Raw) (b2 : Raw) :
    Raw :=
  let f1 := fit a (q 7.5365557) ( -ᵥ₂ (q 37.60463)) (q 71.745953) ( -ᵥ₂ (q 46.83552)) ( -ᵥ₂ (q 2.467982)) ( -ᵥ₂ (q 0.50272)) (q 8.0956883)
  let f2 := fit a ( -ᵥ₂ (q 359.44)) (q 1825.6) ( -ᵥ₂ (q 3168.0)) (q 1884.2) ( -ᵥ₂ (q 0.82376)) ( -ᵥ₂ (q 3.1935)) (q 3.709)
  let f3 := fit a (q 1550.9) ( -ᵥ₂ (q 5070.1)) (q 6534.6) ( -ᵥ₂ (q 3288.7)) ( -ᵥ₂ (q 2.7171)) (q 2.0883) (q 0.0)
  let f4 := fit a ( -ᵥ₂ (q 1.19932)) (q 9.063632) ( -ᵥ₂ (q 17.9482)) (q 11.34027) (q 20.52142) ( -ᵥ₂ (q 56.6377)) (q 40.53683)
  let f5 := fit a ( -ᵥ₂ (q 1911.28)) (q 21390.175) ( -ᵥ₂ (q 51320.7)) (q 37064.54) (q 1103.742) ( -ᵥ₂ (q 3264.61)) (q 2556.181)
  let f6 := fit a (q 9236.9) ( -ᵥ₂ (q 129430.0)) (q 357230.0) ( -ᵥ₂ (q 315530.0)) (q 1390.2) ( -ᵥ₂ (q 4518.2)) (q 4241.6)
  let chi := zBar *ᵥ₂ f1 +ᵥ₂ zBar ^ᵥ₂ 5 *ᵥ₂ f2 +ᵥ₂ zBar ^ᵥ₂ 8 *ᵥ₂ f3
  m *ᵥ₂ (pref *ᵥ₂ u *ᵥ₂ b1 +ᵥ₂ pref *ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ C *ᵥ₂ khs *ᵥ₂ b2 *ᵥ₂ ((q 1) +ᵥ₂ chi) /ᵥ₂ (q 2) -ᵥ₂
    s ^ᵥ₂ 3 *ᵥ₂ zBar *ᵥ₂ f4 *ᵥ₂ Raw.ex (zBar *ᵥ₂ (zBar *ᵥ₂ f6 +ᵥ₂ f5)) *ᵥ₂ u ^ᵥ₂ 3)

@[inline] def pieces (m : Raw) (x : Raw) (u : Raw) (a : Raw) (r : Raw) (z : Raw) :
    Raw × Raw × Raw :=
  let s := (q 1) -ᵥ₂ z
  let C := prefactor r a
  let α := C *ᵥ₂ ((q 1) /ᵥ₂ (a -ᵥ₂ (q 3)) -ᵥ₂ (q 1) /ᵥ₂ (r -ᵥ₂ (q 3)))
  let w := z *ᵥ₂ x ^ᵥ₂ 3
  let aa := moment z x a
  let rr := moment z x r
  let aa2 := moment z x ((q 2) *ᵥ₂ a)
  let ar := moment z x (a +ᵥ₂ r)
  let rr2 := moment z x ((q 2) *ᵥ₂ r)
  let b1 := aa.1 -ᵥ₂ rr.1
  let db1 := aa.2 -ᵥ₂ rr.2
  let b2 := aa2.1 -ᵥ₂ (q 2) *ᵥ₂ ar.1 +ᵥ₂ rr2.1
  let db2 := aa2.2 -ᵥ₂ (q 2) *ᵥ₂ ar.2 +ᵥ₂ rr2.2
  let k := hsFactor z
  let g1 := C *ᵥ₂ ((q 3) *ᵥ₂ (s *ᵥ₂ b1 +ᵥ₂ z *ᵥ₂ db1) -ᵥ₂ s *ᵥ₂ (aa.1 *ᵥ₂ a -ᵥ₂ rr.1 *ᵥ₂ r))
  let g2 := C ^ᵥ₂ 2 *ᵥ₂ ((q 3) /ᵥ₂ (q 2) *ᵥ₂ (k *ᵥ₂ (s *ᵥ₂ b2) +ᵥ₂ z *ᵥ₂ (hsSlope z *ᵥ₂ (s *ᵥ₂ b2) +ᵥ₂ k *ᵥ₂ db2)) -ᵥ₂
    s *ᵥ₂ (rr2.1 *ᵥ₂ r -ᵥ₂ ar.1 *ᵥ₂ (a +ᵥ₂ r) +ᵥ₂ aa2.1 *ᵥ₂ a) *ᵥ₂ k)
  let f := Raw.ex ((q 20) *ᵥ₂ ((q 0.57) -ᵥ₂ α))
  let gamma := w *ᵥ₂ (Raw.ex u -ᵥ₂ (q 1)) *ᵥ₂ (q 10) *ᵥ₂ ((q 1) -ᵥ₂ (f -ᵥ₂ (q 1)) /ᵥ₂ (f +ᵥ₂ (q 1))) *ᵥ₂ Raw.ex ( -ᵥ₂ w *ᵥ₂ (q 6.7) -ᵥ₂ w ^ᵥ₂ 2 *ᵥ₂ (q 8))
  let N := u *ᵥ₂ g1 +ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ g2 *ᵥ₂ ((q 1) +ᵥ₂ gamma)
  let B := m *ᵥ₂ (((q 4) *ᵥ₂ z -ᵥ₂ (q 3) *ᵥ₂ z ^ᵥ₂ 2) *ᵥ₂ s) +ᵥ₂ bulk s m u α C w k ((q 12) *ᵥ₂ z *ᵥ₂ C) b1 b2
  (B,cap s (x -ᵥ₂ (q 1)),N)

end Num
end

set_option maxHeartbeats 2600000 in
theorem read_eq {U : Inputs} {m x u a r z : F}
    (M : V U m) (X : V U x) (H : V U u) (A : V U a) (R : V U r) (Z : V U z) :
    let v := Exact.pieces M X H A R Z
    (v.1.read,v.2.1.read,v.2.2.read) = Num.pieces M.read X.read H.read A.read R.read Z.read := by
  dsimp only [Exact.pieces, Num.pieces, Exact.moment, Num.moment,
    Exact.cap, Num.cap, Exact.bulk, Num.bulk]
  simp
  exact ⟨rfl,rfl,rfl⟩

def input (x : I) : Inputs := ⟨x.var,J.const (band octane)⟩

def polyBox (x : I) :=
  Num.pieces (Raw.q octane.m) ((Raw.q octane.bh.σ).div (Raw.fixed (band octane)))
    ((Raw.q octane.bh.e).div (Raw.q octane.bh.T)) (Raw.q 6) (Raw.q octane.bh.p)
    (Raw.density (input x))

def target : I := (Global.packing octane (I.pt 1)).mul (I.pt (101325/octane.rt))

local infixl:65 " +₁ " => J.add
def js (a b : J) := J.add a b.neg
local infixl:65 " -₁ " => js
local infixl:70 " *₁ " => J.mul

def cj (r : ℚ) := J.const (I.pt r)

structure Data where
  f : J
  g : J
  p : J
  s : J
  ok : Bool

/-- Enclose A, G, p and s, with derivatives along the packing axis. -/
def data (x : I) : Data :=
  let (b,p,n) := polyBox x
  let z := x.var
  let s := cj 1 -₁ z
  let t := s *₁ s *₁ s
  let h := t +₁ (cj 3 *₁ p.a +₁ s *₁ p.b)
  let j := cj 3 *₁ b.a +₁ s *₁ b.b
  let k := cj 1 -₁ cj octane.m
  let f := (z -₁ J.const target) *₁ t *₁ s +₁ z *₁ z *₁ (j +₁ k *₁ h)
  let g := z *₁ z *₁ k *₁ (t *₁ (cj 4 *₁ n.a +₁ s *₁ n.b) -₁ n.a *₁ h)
  ⟨f,g,p.a,s,b.ok && p.ok && n.ok⟩

def expBound (x : I) :=
  if x.hi ≤ -60 then (⟨0,1/10^20⟩ : I)
  else if x.hi ≤ 35 then x.ex else I.pt 0

def expOK (x : I) := decide (x.hi ≤ -60) || (decide (x.hi ≤ 35) && x.exOK)

def Data.eval (d : Data) :=
  let t := d.s *₁ d.s *₁ d.s
  let r := d.p *₁ t.inv
  let v := expBound r.v
  let e : J := ⟨v,v.mul r.t⟩
  (t *₁ e *₁ d.f +₁ d.g,d.ok && t.v.nz && expOK r.v)

/-- Works even when the right endpoint is the pole. -/
def uniform (d : Data) :=
  d.ok && decide ((d.f.v.hi < 0 ∧ d.g.v.hi < 0) ∨ (0 < d.f.v.lo ∧ 0 < d.g.v.lo))

def clear (x : I) :=
  let d := data x
  uniform d || (d.eval.2 && (d.eval.1.v.nz ||
    (let m := (data (I.pt (Global.mid x))).eval
     m.2 && decide (x.lo ≤ x.hi ∧ d.eval.1.t.lo ≤ d.eval.1.t.hi) &&
       (Slope.shift m.1.v d.eval.1.t x (Global.mid x)).nz)))

def steep (up : Bool) (x : I) :=
  let e := (data x).eval
  e.2 && (if up then decide (0 < e.1.t.lo) else decide (e.1.t.hi < 0))

def uniqueBox (up : Bool) (x : I) :=
  let e := (data x).eval
  let a := (data (I.pt x.lo)).eval
  let b := (data (I.pt x.hi)).eval
  e.2 && Global.cover (steep up) 5 x && a.2 && b.2 && decide (x.lo < x.hi ∧
    ((a.1.v.hi < 0 ∧ 0 < b.1.v.lo) ∨ (b.1.v.hi < 0 ∧ 0 < a.1.v.lo)))

variable {d z : ℝ} {x : I}

theorem target_ok (hd : (band octane).Mem d) : target.Mem (goal octane d) := by
  have h := (Global.packing_mem hd (I.mem_pt 1)).mul (I.mem_pt (101325/octane.rt))
  unfold goal k Edge.scale PC.packing numberScale
  unfold Global.eta at h
  push_cast at h ⊢
  convert h using 1
  · rfl
  · ring

theorem subJ {a b : J} {f g : ℝ → ℝ} (h : a.Tracks f z) (k : b.Tracks g z) :
    (js a b).Tracks (fun y => f y - g y) z := by
  simpa only [js,sub_eq_add_neg] using h.add k.neg

def Valid (x : I) (w : Raw) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ∀ t, x.Mem t →
    HasDerivAt f (g t) t ∧ w.a.Tracks f t ∧ w.b.Tracks g t

theorem valid {f : F} (v : V (input x) f) (ok : v.read.ok)
    (hd : (band octane).Mem d) : Valid x v.read (f d) := by
  obtain ⟨g,h⟩ := v.sound ok (fun _ => d) (fun t => t)
  exact ⟨g,fun _ ht => h _ (J.fixed hd) (I.variable_ok ht)⟩

set_option maxHeartbeats 1800000 in
theorem parts_ok (hd : (band octane).Mem d) (ok : (data x).ok) :
    Valid x (polyBox x).1 (B octane d) ∧
    Valid x (polyBox x).2.1 (P octane d) ∧
    Valid x (polyBox x).2.2 (N octane d) := by
  let u := input x
  let y := Exact.pieces (V.q u octane.m) ((V.q u octane.bh.σ).div (V.diameter u))
    ((V.q u octane.bh.e).div (V.q u octane.bh.T)) (V.q u 6) (V.q u octane.bh.p)
    (V.density u)
  have he : (y.1.read,y.2.1.read,y.2.2.read) = polyBox x := read_eq ..
  change ((polyBox x).1.ok && (polyBox x).2.1.ok && (polyBox x).2.2.ok) = true at ok
  rw [← he] at ok ⊢
  simp only [Bool.and_eq_true] at ok
  exact ⟨valid y.1 ok.1.1 hd,valid y.2.1 ok.1.2 hd,valid y.2.2 ok.2 hd⟩

noncomputable def aFun (d : ℝ) (b p : ℝ → ℝ) (z : ℝ) :=
  A octane.m (goal octane d) z (B octane d z) (P octane d z) (b z) (p z)
noncomputable def gFun (d : ℝ) (p n : ℝ → ℝ) (z : ℝ) :=
  G octane.m z (P octane d z) (N octane d z) (p z) (n z)

def OnBox (x : I) (d : ℝ) (w : Data) : Prop :=
  ∃ b p n : ℝ → ℝ, ∀ z, x.Mem z →
    HasDerivAt (B octane d) (b z) z ∧ HasDerivAt (P octane d) (p z) z ∧
    HasDerivAt (N octane d) (n z) z ∧
    w.f.Tracks (aFun d b p) z ∧ w.g.Tracks (gFun d p n) z ∧
    w.p.Tracks (P octane d) z ∧ w.s.Tracks (fun t => 1-t) z

set_option maxHeartbeats 1600000 in
theorem data_ok (hd : (band octane).Mem d) (ok : (data x).ok) :
    OnBox x d (data x) := by
  obtain ⟨⟨b,hb⟩,⟨p,hp⟩,⟨n,hn⟩⟩ := parts_ok hd ok
  refine ⟨b,p,n,?_⟩
  intro z hz
  obtain ⟨db,bj,bk⟩ := hb z hz
  obtain ⟨dp,pj,pk⟩ := hp z hz
  obtain ⟨dn,nj,nk⟩ := hn z hz
  have a := I.variable_ok hz
  have one : (cj 1).Tracks (fun _ => 1) z := J.fixed (by simpa using I.mem_pt 1)
  have three : (cj 3).Tracks (fun _ => 3) z := J.fixed (by simpa using I.mem_pt 3)
  have four : (cj 4).Tracks (fun _ => 4) z := J.fixed (by simpa using I.mem_pt 4)
  have s := subJ one a
  have t := (s.mul s).mul s
  have h := t.add ((three.mul pj).add (s.mul pk))
  have j := (three.mul bj).add (s.mul bk)
  have k := subJ one (J.fixed (I.mem_pt octane.m))
  exact ⟨db,dp,dn,(((subJ a (J.fixed (target_ok hd))).mul t).mul s).add
      ((a.mul a).mul (j.add (k.mul h))),
    ((a.mul a).mul k).mul (subJ (t.mul ((four.mul nj).add (s.mul nk))) (nj.mul h)),pj,s⟩

theorem exp_ok (hz : x.Mem z) (ok : expOK x) : (expBound x).Mem (Real.exp z) := by
  unfold expBound
  split
  · exact Scaled.small_mem (hz.2.trans (by exact_mod_cast ‹x.hi ≤ -60›))
  · simp only [expOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨h,e⟩ := ok.resolve_left ‹¬x.hi ≤ -60›
    rw [ite_eq_left h]
    exact hz.ex e

theorem eval_tracks {w : Data} {a g p : ℝ → ℝ} (ok : w.eval.2)
    (ha : w.f.Tracks a z) (hg : w.g.Tracks g z) (hp : w.p.Tracks p z)
    (hs : w.s.Tracks (fun t => 1-t) z) :
    w.eval.1.Tracks (fun t => W t (p t)*a t + g t) z := by
  simp only [Data.eval,Bool.and_eq_true] at ok
  have h := (hs.mul hs).mul hs
  have b := hp.mul (h.inv ok.1.2)
  have c := exp_ok b.1 ok.2
  let r := w.p.mul ((w.s.mul w.s).mul w.s).inv
  have e : J.Tracks ⟨expBound r.v,(expBound r.v).mul r.t⟩
      (fun t => Real.exp (p t/((1-t)*(1-t)*(1-t)))) z := by
    obtain ⟨u,hu,du⟩ := b.2
    simp only [div_eq_mul_inv]
    exact ⟨c,_,c.mul hu,du.exp⟩
  exact ((h.mul e).mul ha).add hg

theorem eval_ok (hd : (band octane).Mem d) (ok : (data x).eval.2) :
    Slope x (data x).eval.1.t (Y octane d) ∧
    ∀ z, x.Mem z → (data x).eval.1.v.Mem (Y octane d z) := by
  have h := ok
  simp only [Data.eval,Bool.and_eq_true] at h
  obtain ⟨b,p,n,hw⟩ := data_ok hd h.1.1
  let v := fun t => W t (P octane d t)*aFun d b p t + gFun d p n t
  have H (t : ℝ) (ht : x.Mem t) : Y octane d t = v t ∧ (data x).eval.1.Tracks v t := by
    obtain ⟨db,dp,dn,ha,hg,hp,hs⟩ := hw t ht
    refine ⟨?_,eval_tracks ok ha hg hp hs⟩
    unfold Y
    rw [db.deriv,dp.deriv,dn.deriv]
    rfl
  refine ⟨Slope.make (g:=v) (fun t ht => ⟨(H t ht).1,(H t ht).2.2⟩),?_⟩
  intro t ht
  rw [(H t ht).1]
  exact (H t ht).2.1

theorem uniform_ok (hd : (band octane).Mem d) (ok : uniform (data x))
    (hx : x.Mem z) (hz : z < 1) : Y octane d z ≠ 0 := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨b,p,n,h⟩ := data_ok hd ok.1
  obtain ⟨db,dp,dn,ha,hg,_,_⟩ := h z hx
  have hW : 0 < W z (P octane d z) := by unfold W; have := sub_pos.mpr hz; positivity
  unfold Y
  rw [db.deriv,dp.deriv,dn.deriv]
  change W z (P octane d z)*aFun d b p z + gFun d p n z ≠ 0
  rcases ok.2 with ⟨a,g⟩|⟨a,g⟩
  · exact (add_neg (mul_neg_of_pos_of_neg hW (ha.1.2.trans_lt (by exact_mod_cast a)))
      (hg.1.2.trans_lt (by exact_mod_cast g))).ne
  exact (add_pos (mul_pos hW (I.pos ha.1 a)) (I.pos hg.1 g)).ne'

theorem clear_ok (hd : (band octane).Mem d) (ok : clear x)
    (hx : x.Mem z) (hz : z < 1) : Y octane d z ≠ 0 := by
  simp only [clear,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with h | ⟨e,m⟩
  · exact uniform_ok hd h hx hz
  obtain ⟨s,h⟩ := eval_ok hd e
  rcases m with h₁|⟨⟨h₂,ord,ord'⟩,h₃⟩
  · exact ((h z hx).inv h₁).2
  have ha : x.Mem (Global.mid x) := by
    constructor
    · exact_mod_cast (show x.lo ≤ Global.mid x by unfold Global.mid; linarith)
    · exact_mod_cast (show Global.mid x ≤ x.hi by unfold Global.mid; linarith)
  have hm := (eval_ok hd h₂).2 _ (I.mem_pt (Global.mid x))
  exact ((s.move ha hx hm hx ord').inv h₃).2

theorem k_pos (hd : (band octane).Mem d) : 0 < k octane d := by
  have h : 0 < d := I.pos hd (by decide +kernel)
  unfold k Edge.scale PC.packing numberScale
  have hm : 0 < (octane.m:ℝ) := by exact_mod_cast (show 0 < octane.m by decide +kernel)
  positivity

theorem equiv (hd : (band octane).Mem d) (ok : (data x).ok) (hx : x.Mem z) (hz : z < 1) :
    Y octane d z = 0 ↔ octane.P d (z/k octane d) = 101325 := by
  obtain ⟨b,p,n,h⟩ := data_ok hd ok
  obtain ⟨db,dp,dn,_⟩ := h z hx
  exact criterion octane (by rfl) (I.pos hd (by decide +kernel)) (k_pos hd)
    (by exact_mod_cast (show 0 < octane.rt by decide +kernel)) hz
    db.differentiableAt dp.differentiableAt dn.differentiableAt

def roots (d : ℝ) (x : I) :=
  {z : ℝ | z ∈ Ioc (x.lo:ℝ) (x.hi:ℝ) ∧ z < 1 ∧ octane.P d (z/k octane d) = 101325}

def Count (d : ℝ) (x : I) (n : ℕ) :=
  (roots d x).Finite ∧ (roots d x).ncard = n

theorem zero_ok (hd : (band octane).Mem d) {depth : ℕ}
    (ok : Global.cover clear depth x) : Count d x 0 := by
  have he : roots d x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,lt,e⟩
    have aux (w : I) (h : clear w) (t : ℝ) (ht : w.Mem t) (hl : t < 1) :
        octane.P d (t/k octane d) ≠ 101325 := by
      have hw : (data w).ok := by
        simp only [clear,uniform,Data.eval,Bool.or_eq_true,Bool.and_eq_true] at h
        exact h.elim (fun l => l.1) (fun r => r.1.1.1)
      exact mt (equiv hd hw ht hl).mpr (clear_ok hd h ht hl)
    exact Global.cover_ok (P:=fun t => t < 1 → octane.P d (t/k octane d) ≠ 101325)
      aux ok z ⟨hz.1.le,hz.2⟩ lt e
  simp [Count,he]

noncomputable def orient (up : Bool) (d t : ℝ) := if up then Y octane d t else -Y octane d t

theorem steep_ok {up : Bool} (hd : (band octane).Mem d) (h : steep up x) :
    StrictMonoOn (orient up d) x.set := by
  simp only [steep,Bool.and_eq_true] at h
  have hs := (eval_ok hd h.1).1
  cases up with
  | true => exact hs.mono (of_decide_eq_true h.2)
  | false =>
    have hn : (data x).eval.1.t.hi < 0 := of_decide_eq_true h.2
    intro a ha b hb lt
    obtain ⟨v,hv,e⟩ := hs.sec a b ha hb lt.ne
    have hv' : v < 0 := hv.2.trans_lt (by exact_mod_cast hn)
    exact neg_lt_neg (sub_neg.mp (e.trans_lt (mul_neg_of_neg_of_pos hv' (sub_pos.mpr lt))))

open Global (mid left right cover)

/-- Patch strict slopes of the same sign across adjacent subintervals. -/
theorem glue {f : ℝ → ℝ} (l : StrictMonoOn f (left x).set)
    (r : StrictMonoOn f (right x).set) : StrictMonoOn f x.set := by
  intro a ha b hb lt
  rcases le_or_gt b (mid x:ℝ) with bl|br
  · exact l ⟨ha.1,lt.le.trans bl⟩ ⟨hb.1,bl⟩ lt
  rcases le_or_gt (mid x:ℝ) a with ar|al
  · exact r ⟨ar,ha.2⟩ ⟨ar.trans lt.le,hb.2⟩ lt
  exact (l ⟨ha.1,al.le⟩ ⟨ha.1.trans al.le,le_rfl⟩ al).trans
    (r ⟨le_rfl,br.le.trans hb.2⟩ ⟨br.le,hb.2⟩ br)

theorem monotone {up : Bool} {n : ℕ} (hd : (band octane).Mem d)
    (h : cover (steep up) n x) : StrictMonoOn (orient up d) x.set := by
  induction n generalizing x with
  | zero => exact steep_ok hd h
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨a,b⟩
    · exact steep_ok hd h
    exact glue (ih a) (ih b)

theorem one_ok {up : Bool} (hd : (band octane).Mem d) (ok : uniqueBox up x) (top : x.hi < 1) :
    Count d x 1 := by
  simp only [uniqueBox,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,hr⟩,ha⟩,hb⟩,lt,ends⟩ := ok
  have hs := (eval_ok hd h).1
  have hl := (eval_ok hd ha).2 _ (I.mem_pt x.lo)
  have hu := (eval_ok hd hb).2 _ (I.mem_pt x.hi)
  have hle : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast lt.le
  have aux : ∃ c ∈ Icc (x.lo:ℝ) (x.hi:ℝ), Y octane d c = 0 ∧ Y octane d x.lo ≠ 0 := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · have h₁ : Y octane d x.lo < 0 := hl.2.trans_lt (by exact_mod_cast a)
      have h₂ : 0 < Y octane d x.hi := I.pos hu b
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₁.ne⟩
    · have h₁ : Y octane d x.hi < 0 := hu.2.trans_lt (by exact_mod_cast a)
      have h₂ : 0 < Y octane d x.lo := I.pos hl b
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc' hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₂.ne'⟩
  obtain ⟨c,hc,e,ne⟩ := aux
  simp only [Data.eval,Bool.and_eq_true] at h
  have he : roots d x = {c} := by
    ext y
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hy,lt',ey⟩
      have h' : x.Mem y := ⟨hy.1.le,hy.2⟩
      have y0 := (equiv hd h.1.1 h' lt').mpr ey
      apply (monotone hd hr).injOn h' hc
      simp only [orient,y0,e]
    · intro hyc
      subst y
      have l : c < 1 := hc.2.trans_lt (by exact_mod_cast top)
      exact ⟨⟨lt_of_le_of_ne hc.1 (fun eq => ne (eq.symm ▸ e)),hc.2⟩,l,
        (equiv hd h.1.1 hc l).mp e⟩
  simp [Count,he]

theorem join {l m h : ℚ} {a b : ℕ} (lo : l ≤ m) (hi : m ≤ h)
    (ha : Count d ⟨l,m⟩ a) (hb : Count d ⟨m,h⟩ b) : Count d ⟨l,h⟩ (a+b) := by
  have e : roots d ⟨l,h⟩ = roots d ⟨l,m⟩ ∪ roots d ⟨m,h⟩ := by
    have l' : (l:ℝ) ≤ m := by exact_mod_cast lo
    have h' : (m:ℝ) ≤ h := by exact_mod_cast hi
    ext z
    simp only [roots,mem_ofPred_eq,mem_union,mem_Ioc]
    constructor
    · rintro ⟨⟨a,b⟩,p⟩
      rcases le_or_gt z (m:ℝ) with t|t
      · exact Or.inl ⟨⟨a,t⟩,p⟩
      · exact Or.inr ⟨⟨t,b⟩,p⟩
    · rintro (⟨⟨a,b⟩,p⟩|⟨⟨a,b⟩,p⟩)
      · exact ⟨⟨a,b.trans h'⟩,p⟩
      · exact ⟨⟨l'.trans_lt a,b⟩,p⟩
  have dis : Disjoint (roots d ⟨l,m⟩) (roots d ⟨m,h⟩) :=
    disjoint_left.mpr fun _ p q => (not_lt_of_ge p.1.2) q.1.1
  unfold Count
  rw [e,ncard_union_eq dis ha.1 hb.1,ha.2,hb.2]
  exact ⟨ha.1.union hb.1,rfl⟩

#print axioms zero_ok
#print axioms one_ok

/- Alternating empty intervals and isolating intervals. Use 1 as a boundary
only. The predicate roots explicitly excludes it. -/
theorem gap1 (hd : (band octane).Mem d) : Count d ⟨0,0.115⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root1 (hd : (band octane).Mem d) : Count d ⟨0.115,0.1158⟩ 1 :=
  one_ok (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap2 (hd : (band octane).Mem d) : Count d ⟨0.1158,0.3424⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root2 (hd : (band octane).Mem d) : Count d ⟨0.3424,0.3436⟩ 1 :=
  one_ok (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap3 (hd : (band octane).Mem d) : Count d ⟨0.3436,0.534⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root3 (hd : (band octane).Mem d) : Count d ⟨0.534,0.535⟩ 1 :=
  one_ok (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap4 (hd : (band octane).Mem d) : Count d ⟨0.535,0.7902⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root4 (hd : (band octane).Mem d) : Count d ⟨0.7902,0.7908⟩ 1 :=
  one_ok (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap5 (hd : (band octane).Mem d) : Count d ⟨0.7908,0.9788⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root5 (hd : (band octane).Mem d) : Count d ⟨0.9788,0.9812⟩ 1 :=
  one_ok (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap6 (hd : (band octane).Mem d) : Count d ⟨0.9812,0.999479⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem root6 (hd : (band octane).Mem d) : Count d ⟨0.999479,0.999481⟩ 1 :=
  one_ok (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap7 (hd : (band octane).Mem d) : Count d ⟨0.999481,1⟩ 0 :=
  zero_ok (depth:=16) hd (by native_decide)

theorem counted (hd : (band octane).Mem d) : Count d ⟨0,1⟩ 6 := by
  have c1 := join (by decide +kernel) (by decide +kernel) (gap1 hd) (root1 hd)
  have c2 := join (by decide +kernel) (by decide +kernel) c1 (gap2 hd)
  have c3 := join (by decide +kernel) (by decide +kernel) c2 (root2 hd)
  have c4 := join (by decide +kernel) (by decide +kernel) c3 (gap3 hd)
  have c5 := join (by decide +kernel) (by decide +kernel) c4 (root3 hd)
  have c6 := join (by decide +kernel) (by decide +kernel) c5 (gap4 hd)
  have c7 := join (by decide +kernel) (by decide +kernel) c6 (root4 hd)
  have c8 := join (by decide +kernel) (by decide +kernel) c7 (gap5 hd)
  have c9 := join (by decide +kernel) (by decide +kernel) c8 (root5 hd)
  have c10 := join (by decide +kernel) (by decide +kernel) c9 (gap6 hd)
  have c11 := join (by decide +kernel) (by decide +kernel) c10 (root6 hd)
  have c12 := join (by decide +kernel) (by decide +kernel) c11 (gap7 hd)
  exact c12

/-- The packing fractions solving the original model, with d held fixed
across the isotherm. There is no continuation across the pole. -/
def solutions (d : ℝ) : Set ℝ :=
  {z | z ∈ Ioo (0:ℝ) 1 ∧ octane.P d (z / k octane d) = 101325}

theorem six_in_band (hd : (band octane).Mem d) :
    (solutions d).Finite ∧ (solutions d).ncard = 6 := by
  have h : solutions d = roots d ⟨0,1⟩ := by
    ext z
    simp only [solutions,roots,mem_ofPred_eq,mem_Ioo,mem_Ioc,Rat.cast_zero,Rat.cast_one]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.le⟩,b,c⟩,fun ⟨⟨a,_⟩,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩
  rw [h]
  exact counted hd

/-- In particular, the exact Barker–Henderson integral, including its lower tail. -/
theorem six_exact :
    (solutions octane.bh.exactD).Finite ∧ (solutions octane.bh.exactD).ncard = 6 :=
  six_in_band octane_BH

/-- Equivalent formulation in mol/m³ using the original packing map. -/
def densities (d : ℝ) : Set ℝ :=
  {c | Global.eta octane d c ∈ Ioo (0:ℝ) 1 ∧ octane.P d c = 101325}

theorem six_densities (hd : (band octane).Mem d) :
    (densities d).Finite ∧ (densities d).ncard = 6 := by
  have hk := (k_pos hd).ne'
  have scale (c : ℝ) : Global.eta octane d c = c * k octane d := by
    unfold Global.eta k Edge.scale PC.packing numberScale
    push_cast
    ring
  have eq : densities d = (fun z => z / k octane d) '' solutions d := by
    ext c
    constructor
    · rintro ⟨h,e⟩
      rw [scale] at h
      exact ⟨c*k octane d,⟨h,by rwa [mul_div_cancel_right₀ _ hk]⟩,mul_div_cancel_right₀ _ hk⟩
    · rintro ⟨z,⟨h,e⟩,rfl⟩
      exact ⟨by rwa [scale,div_mul_cancel₀ _ hk],e⟩
  have hinj : Function.Injective (fun z => z / k octane d) := by
    intro x y h
    simpa only [div_mul_cancel₀ _ hk] using congrArg (· * k octane d) h
  rw [eq,Set.ncard_image_of_injective _ hinj]
  exact ⟨(six_in_band hd).1.image _,(six_in_band hd).2⟩

theorem six_exact_densities :
    (densities octane.bh.exactD).Finite ∧ (densities octane.bh.exactD).ncard = 6 :=
  six_densities octane_BH

#print axioms six_in_band
#print axioms six_exact
#print axioms six_exact_densities

end MieCheck.Six
