module

public import ThermoDerivatives.Reduced

/-!
# TH-02 pure-fluid ideal reference and dilute limit

Amount varies only in the pure-fluid
chemical potential theorem. The virial expansion uses a smooth extension of
the residual alone through c = 0. It never takes log 0. -/
@[expose] public section

noncomputable section
open Filter Topology Asymptotics
namespace LeanSAFT.TH02.Reduced
open TH03 (State partial_regular)
variable {T V n R : ℝ} {a r : Field2} {b : ℝ → ℝ} {F : State 1 → ℝ}

def pure (T V n : ℝ) : State 1 := (T,V,fun _ => n)

theorem amount_rate (T V n : ℝ) :
    HasDerivAt (pure T V) (TH03.eN 0) n := by
  have hd : HasDerivAt (fun z : ℝ => fun _ : Fin 1 => z) (Pi.single (0 : Fin 1) (1 : ℝ)) n := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, Pi.single_eq_same]
    exact hasDerivAt_id' n
  exact (hasDerivAt_const n T).prodMk ((hasDerivAt_const n V).prodMk hd)

theorem mu_eq (hF : DifferentiableAt ℝ F (pure T V n))
    (hA : ∀ z, F (pure T V z) = z*R*T*a (T,z/V))
    (ha : ContDiffAt ℝ 2 a (T,n/V)) :
    TH03.mu F 0 (pure T V n) = R*T*(a (T,n/V) + n/V*dC a (T,n/V)) := by
  have hf := hF.hasFDerivAt.comp_hasDerivAt_of_eq n (amount_rate T V n) rfl
  have h := (rateC (ha.differentiableAt (by norm_num))).comp n ((hasDerivAt_id' n).div_const V)
  have hm := (((hasDerivAt_id' n).mul_const R).mul_const T).fun_mul h
  have h1 := hf.unique (hm.congr_of_eventuallyEq (Eventually.of_forall hA))
  unfold TH03.mu TH03.partialAlong
  rw [h1]
  simp only [Function.comp_apply]
  ring

/-- The ideal reference is itself differentiated in the extensive coordinates. -/
theorem ideal_mu (hF : DifferentiableAt ℝ F (pure T V n))
    (hA : ∀ z, F (pure T V z) = z*R*T*total b (fun _ => 0) (T,z/V))
    (hb : ContDiffAt ℝ 2 b T) (hc : 0 < n/V) :
    TH03.mu F 0 (pure T V n) = R*T*(b T + Real.log (n/V) + 1) := by
  have hr : ContDiffAt ℝ 2 (fun _ : TH03.Plane => (0 : ℝ)) (T,n/V) := contDiffAt_const
  have ha := total_regular (q := (T,n/V)) hb hr hc.ne'
  rw [mu_eq hF hA ha, total_c (q := (T,n/V)) hb hr hc.ne']
  simp [total, dC, dV, TH03.partialAlong]
  exact Or.inl (by simpa only [inv_div] using mul_inv_cancel₀ hc.ne')

/-- A continuous zero-density extension fixes the residual offset. The C²
assumption also yields the vanishing residual contribution to Z. -/
theorem dilute_reference (hr : ContDiffAt ℝ 2 r (T,0)) (hzero : r (T,0) = 0) :
    Tendsto (fun c => r (T,c)) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun c => c*dC r (T,c)) (𝓝 0) (𝓝 0) := by
  have hl : Tendsto (fun c : ℝ => (T,c)) (𝓝 0) (𝓝 (T,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hd : ContinuousAt (dC r) (T,0) := (partial_regular (m := 1) hr (0,1)).continuousAt
  constructor
  · simpa only [Function.comp_def, hzero] using hr.continuousAt.tendsto.comp hl
  · simpa only [Function.comp_def, id_eq, zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul (hd.tendsto.comp hl)

/-- For the chosen split, take the ideal reference with the same b at the
same T and pressure. The ideal concentration is c Z since p = c R T Z.
Interpret the offset as the dilute limit when dilute_reference holds. -/
theorem pure_fugacity {I : State 1 → ℝ} {ni : ℝ} (hF : DifferentiableAt ℝ F (pure T V n))
    (hA : ∀ z, F (pure T V z) = z*R*T*total b r (T,z/V))
    (hb : ContDiffAt ℝ 2 b T) (hr : ContDiffAt ℝ 2 r (T,n/V))
    (hi : DifferentiableAt ℝ I (pure T V ni))
    (hiA : ∀ z, I (pure T V z) = z*R*T*total b (fun _ => 0) (T,z/V))
    (hci : ni/V = n/V*Formula.z (n/V) (dC r (T,n/V)))
    (hc : 0 < n/V) (hrt : R*T ≠ 0)
    (hz : 0 < Formula.z (n/V) (dC r (T,n/V))) :
    let c := n/V
    let Z := Formula.z c (dC r (T,c))
    (TH03.mu F 0 (pure T V n) - TH03.mu I 0 (pure T V ni))/(R*T) =
      r (T,c) + Z - 1 - Real.log Z := by
  have ha := total_regular (q := (T,n/V)) hb hr hc.ne'
  dsimp only
  rw [mu_eq hF hA ha, total_c (q := (T,n/V)) hb hr hc.ne',
    ideal_mu hi hiA hb (by rw [hci]; exact mul_pos hc hz), hci, Real.log_mul hc.ne' hz.ne']
  have h1 : n/V * (1/(n/V)) = 1 := by rw [one_div, mul_inv_cancel₀ hc.ne']
  simp only [total, Formula.z]
  rw [mul_add (n/V) (1/(n/V)), h1]
  apply (div_eq_iff hrt).mpr
  ring

/-- C² regularity through zero gives both virial coefficients, including
the little-o remainder. The density variable here is molar. -/
theorem virial (hr : ContDiffAt ℝ 2 r (T,0)) :
    (fun c : ℝ => Formula.z c (dC r (T,c)) -
      (1 + dC r (T,0)*c + dC (dC r) (T,0)*c^2)) =o[𝓝 0] fun c => c^2 := by
  have hd : DifferentiableAt ℝ (dC r) (T,0) :=
    (partial_regular (m := 1) hr (0,1)).differentiableAt one_ne_zero
  have h := (rateC hd).isLittleO.mul_isBigO (isBigO_refl (fun c : ℝ => c) (𝓝 0))
  apply h.congr
  · intro c
    simp only [Formula.z, smul_eq_mul]
    ring
  · intro c
    ring

end LeanSAFT.TH02.Reduced
