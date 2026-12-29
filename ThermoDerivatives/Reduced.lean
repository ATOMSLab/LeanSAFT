module

public import ThermoDerivatives.Responses
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# TH-02 in temperature and density coordinates

On the fixed-inventory plane use A = n R T a(T,n/V). The reduced plane has
coordinates T,c. The operator `dC` differentiates in c at fixed T.
All temperatures and volumes are absolute. R may also stand for kB with counts. -/
@[expose] public section

noncomputable section
open Filter Topology
namespace LeanSAFT.TH02.Reduced
open TH03 (Plane State partialAlong partial_regular)
abbrev dC := dV
def point (n : ℝ) (x : Plane) : Plane := (x.1, n/x.2)
def lift (n R : ℝ) (a : Field2) (x : Plane) := n*R*x.1*a (point n x)
def total (b : ℝ → ℝ) (r : Field2) (q : Plane) := b q.1 + Real.log q.2 + r q

variable {x q : Plane} {n R : ℝ} {a r : Field2} {b : ℝ → ℝ}

theorem rateT (ha : DifferentiableAt ℝ a q) :
    HasDerivAt (fun t => a (t,q.2)) (dT a q) q.1 :=
  ha.hasFDerivAt.comp_hasDerivAt_of_eq q.1
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)) rfl

theorem rateC (ha : DifferentiableAt ℝ a q) :
    HasDerivAt (fun c => a (q.1,c)) (dC a q) q.2 :=
  ha.hasFDerivAt.comp_hasDerivAt_of_eq q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)) rfl

theorem rateDensity (n : ℝ) (hv : x.2 ≠ 0) :
    HasDerivAt (fun V => n/V) (-n/x.2^2) x.2 := by
  simpa using (hasDerivAt_const x.2 n).fun_div (hasDerivAt_id' x.2) hv

theorem point_regular (n : ℝ) (hv : x.2 ≠ 0) : ContDiffAt ℝ 2 (point n) x :=
  contDiffAt_fst.prodMk (contDiffAt_const.fun_div contDiffAt_snd hv)

theorem lift_regular (ha : ContDiffAt ℝ 2 a (point n x)) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 2 (lift n R a) x :=
  (contDiffAt_const.mul contDiffAt_fst).mul (ha.comp x (point_regular n hv))

theorem total_regular (hb : ContDiffAt ℝ 2 b q.1) (hr : ContDiffAt ℝ 2 r q)
    (hc : q.2 ≠ 0) : ContDiffAt ℝ 2 (total b r) q :=
  ((hb.comp q contDiffAt_fst).add (contDiffAt_snd.log hc)).add hr

theorem entropy_eq (ha : ContDiffAt ℝ 2 a (point n x)) (hv : x.2 ≠ 0) :
    sliceEntropy (lift n R a) x = Formula.s n R x.1 (a (point n x)) (dT a (point n x)) := by
  have he := (rateT ((lift_regular (R := R) ha hv).differentiableAt (by norm_num))).unique
    (((hasDerivAt_id' x.1).const_mul (n*R)).fun_mul (rateT (ha.differentiableAt (by norm_num))))
  change -dT (lift n R a) x = _
  rw [he]
  simp only [Formula.s, point]
  ring

theorem internal_eq (ha : ContDiffAt ℝ 2 a (point n x)) (hv : x.2 ≠ 0) :
    internal (lift n R a) x = Formula.u n R x.1 (dT a (point n x)) := by
  unfold internal
  rw [entropy_eq ha hv]
  unfold Formula.s Formula.u lift
  ring

theorem cv_eq (ha : ContDiffAt ℝ 2 a (point n x)) (hv : x.2 ≠ 0) :
    cv (lift n R a) x = Formula.cv n R x.1 (dT a (point n x)) (dT (dT a) (point n x)) := by
  have he : internal (lift n R a) =ᶠ[𝓝 x] fun y => Formula.u n R y.1 (dT a (point n y)) := by
    filter_upwards [(point_regular n hv).continuousAt.eventually (ha.eventually (by simp)),
      continuousAt_snd.eventually_ne hv] with y hy hyv
    exact internal_eq hy hyv
  have ht : DifferentiableAt ℝ (dT a) (point n x) :=
    (partial_regular (m := 1) ha (1,0)).differentiableAt one_ne_zero
  let f : Field2 := fun y => Formula.u n R y.1 (dT a (point n y))
  have hf : DifferentiableAt ℝ f x :=
    ((((differentiableAt_const (n*R)).mul differentiableAt_fst).mul differentiableAt_fst).mul
      (ht.comp x ((point_regular n hv).differentiableAt (by norm_num)))).neg
  have t := hasDerivAt_id' x.1
  have ht1 := rateT ht
  have ht2 := (((t.const_mul (n*R)).fun_mul t).fun_mul ht1).neg
  have hz := (rateT hf).unique ht2
  have heq : cv (lift n R a) x = dT f x := by
    unfold cv dT partialAlong
    rw [he.fderiv_eq]
  rw [heq, hz]
  simp only [Formula.cv, point]
  ring

theorem pressure_full (ha : ContDiffAt ℝ 2 a (point n x)) (hv : x.2 ≠ 0) :
    slicePressure (lift n R a) x = (n/x.2)^2 * R*x.1*dC a (point n x) := by
  have hd := (rateC (ha.differentiableAt (by norm_num))).comp x.2 (rateDensity n hv)
  have he := (rateC ((lift_regular (R := R) ha hv).differentiableAt (by norm_num))).unique
    (hd.const_mul (n*R*x.1))
  change -dC (lift n R a) x = _
  rw [he]
  ring

theorem total_c (hb : ContDiffAt ℝ 2 b q.1) (hr : ContDiffAt ℝ 2 r q)
    (hc : q.2 ≠ 0) : dC (total b r) q = 1/q.2 + dC r q := by
  have hd := (rateC ((total_regular hb hr hc).differentiableAt (by norm_num))).unique
    ((((hasDerivAt_id' q.2).log hc).const_add (b q.1)).fun_add (rateC (hr.differentiableAt (by norm_num))))
  exact hd

theorem pressure_eq (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point n x))
    (hn : n ≠ 0) (hv : x.2 ≠ 0) :
    slicePressure (lift n R (total b r)) x = Formula.p R x.1 (n/x.2) (dC r (point n x)) := by
  have hc : (point n x).2 ≠ 0 := div_ne_zero hn hv
  rw [pressure_full (total_regular (q := point n x) hb hr hc) hv, total_c (q := point n x) hb hr hc]
  simp only [Formula.p, Formula.z, point]
  field_simp

theorem p_rates (R : ℝ) (hr : ContDiffAt ℝ 2 r q) :
    HasDerivAt (fun t => Formula.p R t q.2 (dC r (t,q.2)))
      (Formula.pt R q.1 q.2 (dC r q) (dT (dC r) q)) q.1 ∧
    HasDerivAt (fun c => Formula.p R q.1 c (dC r (q.1,c)))
      (Formula.pc R q.1 q.2 (dC r q) (dC (dC r) q)) q.2 := by
  have hdr : DifferentiableAt ℝ (dC r) q :=
    (partial_regular (m := 1) hr (0,1)).differentiableAt one_ne_zero
  have t := hasDerivAt_id' q.1
  have c := hasDerivAt_id' q.2
  constructor
  · have h := (t.const_mul (q.2*R)).fun_mul (((rateT hdr).const_mul q.2).const_add 1)
    convert h using 1
    · rfl
    unfold Formula.pt Formula.z
    ring
  · have h := ((c.mul_const R).mul_const q.1).fun_mul ((c.fun_mul (rateC hdr)).const_add 1)
    convert h using 1
    · rfl
    unfold Formula.pc
    ring

theorem response_inputs (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point n x))
    (hn : n ≠ 0) (hv : x.2 ≠ 0) :
    dT (slicePressure (lift n R (total b r))) x =
      Formula.pt R x.1 (n/x.2) (dC r (point n x)) (dT (dC r) (point n x)) ∧
    dV (slicePressure (lift n R (total b r))) x =
      Formula.pc R x.1 (n/x.2) (dC r (point n x)) (dC (dC r) (point n x)) * (-n/x.2^2) := by
  have hc : (point n x).2 ≠ 0 := div_ne_zero hn hv
  have ha := total_regular (q := point n x) hb hr hc
  have hd := (regular (lift_regular (R := R) ha hv)).2.differentiableAt one_ne_zero
  have he : slicePressure (lift n R (total b r)) =ᶠ[𝓝 x]
      fun y => Formula.p R y.1 (n/y.2) (dC r (point n y)) := by
    filter_upwards [(point_regular n hv).continuousAt.eventually (hr.eventually (by simp)),
      continuousAt_fst.eventually (hb.eventually (by simp)),
      continuousAt_snd.eventually_ne hv] with y hy hyb hyv
    exact pressure_eq hyb hy hn hyv
  obtain ⟨ht, hv'⟩ := p_rates R hr
  constructor
  · apply (rateT hd).unique
    apply ht.congr_of_eventuallyEq
    exact he.comp_tendsto (show Tendsto (fun t => (t,x.2)) (𝓝 x.1) (𝓝 x) from
      (tendsto_id.prodMk_nhds tendsto_const_nhds))
  · apply (rateC hd).unique
    apply (hv'.comp x.2 (rateDensity n hv)).congr_of_eventuallyEq
    exact he.comp_tendsto (show Tendsto (fun V => (x.1,V)) (𝓝 x.2) (𝓝 x) from
      (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem extensive {k : ℕ} {N : Fin k → ℝ} {F : State k → ℝ}
    (hF : DifferentiableAt ℝ F (fixed N x)) (hs : F ∘ fixed N = lift (∑ i, N i) R (total b r))
    (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point (∑ i, N i) x))
    (hn : (∑ i, N i) ≠ 0) (hv : x.2 ≠ 0) :
    let m := ∑ i, N i
    let y := point m x
    TH03.pressure F (fixed N x) = Formula.p R x.1 y.2 (dC r y) ∧
    TH03.entropy F (fixed N x) = Formula.s m R x.1 (total b r y) (dT (total b r) y) := by
  obtain ⟨hp, he⟩ := fixed_partials hF
  rw [hs] at hp he
  exact ⟨hp.symm.trans (pressure_eq hb hr hn hv), he.symm.trans (entropy_eq
    (total_regular (q := point (∑ i, N i) x) hb hr (div_ne_zero hn hv)) hv)⟩

theorem energy_rows (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point n x))
    (hn : n ≠ 0) (hv : x.2 ≠ 0) (ht : x.1 ≠ 0) (hR : R ≠ 0) :
    let A := lift n R (total b r)
    let y := point n x
    let Z := Formula.z y.2 (dC r y)
    slicePressure A x * x.2 / (n*R*x.1) = Z ∧
    enthalpy A x = Formula.h n R x.1 (dT (total b r) y) Z ∧
    gibbs A x = Formula.g n R x.1 (total b r y) Z := by
  have ha := total_regular (q := point n x) hb hr (div_ne_zero hn hv)
  have hp : x.2 * slicePressure (lift n R (total b r)) x =
      n*R*x.1*Formula.z (n/x.2) (dC r (point n x)) := by
    rw [pressure_eq hb hr hn hv]
    unfold Formula.p
    field_simp
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm, hp, mul_comm (n*R*x.1), mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hn hR) ht)]
    rfl
  · unfold enthalpy
    rw [hp, internal_eq ha hv]
    simp only [Formula.u, Formula.h, point]
    ring
  · unfold gibbs
    rw [hp]
    simp only [lift, Formula.g, point]
    ring

theorem bulk_eq (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point n x))
    (hn : n ≠ 0) (hv : x.2 ≠ 0) :
    isothermal (lift n R (total b r)) x =
      n/x.2 * Formula.pc R x.1 (n/x.2) (dC r (point n x)) (dC (dC r) (point n x)) := by
  unfold isothermal
  rw [(response_inputs hb hr hn hv).2]
  field_simp

theorem cp_eq (hb : ContDiffAt ℝ 2 b x.1) (hr : ContDiffAt ℝ 2 r (point n x))
    (hn : n ≠ 0) (hv : x.2 ≠ 0)
    (hpc : Formula.pc R x.1 (n/x.2) (dC r (point n x)) (dC (dC r) (point n x)) ≠ 0) :
    let y := point n x
    let a := total b r
    let pt := Formula.pt R x.1 y.2 (dC r y) (dT (dC r) y)
    let pc := Formula.pc R x.1 y.2 (dC r y) (dC (dC r) y)
    cp (lift n R a) x = Formula.heatP x.1
      (Formula.cv n R x.1 (dT a y) (dT (dT a) y)) pt (pc * (-n/x.2^2)) := by
  have ha := total_regular (q := point n x) hb hr (div_ne_zero hn hv)
  obtain ⟨hpT,hpV⟩ := response_inputs (R := R) hb hr hn hv
  have hne : dV (slicePressure (lift n R (total b r))) x ≠ 0 := by
    rw [hpV]
    exact mul_ne_zero hpc (div_ne_zero (neg_ne_zero.mpr hn) (pow_ne_zero _ hv))
  dsimp only
  rw [cp_formula (lift_regular ha hv) hne, hpT, hpV, cv_eq ha hv]
  rfl

end LeanSAFT.TH02.Reduced
