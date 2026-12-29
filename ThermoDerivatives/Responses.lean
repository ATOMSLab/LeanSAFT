module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import ThermoDerivatives.Calculus
public import ThermoDerivatives.Formula

/-!
# TH-02 response functions at fixed species amounts

Use total A and V, or their molar values on a one-mole basis.
The coordinates are (T,V). Constrained derivatives are TH-03 Jacobian quotients.
Only the theorems with regularity and nonzero denominator hypotheses justify their use.
-/
@[expose] public section

noncomputable section
namespace LeanSAFT.TH02
open LeanSAFT.TH03

abbrev Field2 := Plane → ℝ
abbrev dT (f : Field2) := partialAlong (1, 0) f
abbrev dV (f : Field2) := partialAlong (0, 1) f

/-- Shorthand on the fixed-inventory plane. See `fixed_partials` for the link to TH-03. -/
abbrev slicePressure (A : Field2) (z : Plane) := -dV A z
abbrev sliceEntropy (A : Field2) (z : Plane) := -dT A z
def internal (A : Field2) (z : Plane) := A z + z.1 * sliceEntropy A z
def enthalpy (A : Field2) (z : Plane) := internal A z + z.2 * slicePressure A z
def gibbs (A : Field2) (z : Plane) := A z + z.2 * slicePressure A z
def cv (A : Field2) := dT (internal A)
def cp (A : Field2) := atFixed (enthalpy A) Prod.fst (slicePressure A)
def expansion (A : Field2) (z : Plane) := atFixed Prod.snd Prod.fst (slicePressure A) z / z.2
def isothermal (A : Field2) (z : Plane) := -z.2 * dV (slicePressure A) z
def isentropic (A : Field2) (z : Plane) := -z.2 * atFixed (slicePressure A) Prod.snd (sliceEntropy A) z
def jt (A : Field2) := atFixed Prod.fst (slicePressure A) (enthalpy A)

variable {A : Field2} {x : Plane}

theorem maxwell (h : ContDiffAt ℝ 2 A x) :
    dV (sliceEntropy A) x = dT (slicePressure A) x := by
  unfold sliceEntropy slicePressure dT dV
  rw [partial_neg, partial_neg, partial_commute h]

theorem regular (h : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 1 (sliceEntropy A) x ∧ ContDiffAt ℝ 1 (slicePressure A) x :=
  ⟨(partial_regular (m := 1) h (1,0)).neg, (partial_regular (m := 1) h (0,1)).neg⟩

private theorem productRule {f g b : Field2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b x) (v : Plane) :
    partialAlong v (fun z => f z + g z * b z) x =
      partialAlong v f x + (g x * partialAlong v b x + b x * partialAlong v g x) := by
  unfold partialAlong
  have hm : DifferentiableAt ℝ (fun z => g z * b z) x := hg.mul hb
  rw [fderiv_fun_add hf hm, fderiv_fun_mul hg hb]
  simp

theorem cv_formula (h : ContDiffAt ℝ 2 A x) :
    cv A x = x.1 * dT (sliceEntropy A) x := by
  unfold cv internal dT
  rw [productRule (h.differentiableAt (by norm_num)) differentiableAt_fst
    ((regular h).1.differentiableAt one_ne_zero)]
  simp [partialAlong, fderiv_fst, sliceEntropy, dT]

theorem enthalpy_partials (h : ContDiffAt ℝ 2 A x) :
    dT (enthalpy A) x = cv A x + x.2 * dT (slicePressure A) x ∧
    dV (enthalpy A) x = x.1 * dT (slicePressure A) x + x.2 * dV (slicePressure A) x := by
  have ha := h.differentiableAt (by norm_num)
  have hs := (regular h).1.differentiableAt one_ne_zero
  have hp := (regular h).2.differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (internal A) x := ha.add (differentiableAt_fst.mul hs)
  constructor
  · unfold dT enthalpy
    rw [productRule hu differentiableAt_snd hp]
    simp [cv, dT, partialAlong, fderiv_snd]
  · unfold dV enthalpy
    rw [productRule hu differentiableAt_snd hp]
    unfold internal
    rw [productRule ha differentiableAt_fst hs, ← maxwell h]
    simp [dV, slicePressure, partialAlong, fderiv_snd, fderiv_fst]
    ring

theorem coord (b : Field2) (z : Plane) :
    jac Prod.fst b z = dV b z ∧ jac Prod.snd b z = -dT b z := by
  simp [jac, dV, dT, partialAlong, fderiv_fst, fderiv_snd]

theorem cp_formula (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0) :
    cp A x = Formula.heatP x.1 (cv A x) (dT (slicePressure A) x) (dV (slicePressure A) x) := by
  unfold cp atFixed Formula.heatP
  rw [(coord _ _).1]
  change (dT (enthalpy A) x * dV (slicePressure A) x - dV (enthalpy A) x * dT (slicePressure A) x) / _ = _
  rw [(enthalpy_partials h).1, (enthalpy_partials h).2]
  field_simp
  ring

/-- The same local isobar realizes the two response derivatives. -/
theorem isobar (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0) :
    ∃ γ, LevelCurve Prod.fst (slicePressure A) x γ ∧
      HasDerivAt (Prod.snd ∘ γ) (Formula.isobarSlope (dT (slicePressure A) x) (dV (slicePressure A) x)) x.1 ∧
      HasDerivAt (enthalpy A ∘ γ)
        (Formula.heatP x.1 (cv A x) (dT (slicePressure A) x) (dV (slicePressure A) x)) x.1 := by
  obtain ⟨hs, hp⟩ := regular h
  have hd : DifferentiableAt ℝ (enthalpy A) x :=
    ((h.differentiableAt (by norm_num)).add
      (differentiableAt_fst.mul (hs.differentiableAt one_ne_zero))).add
        (differentiableAt_snd.mul (hp.differentiableAt one_ne_zero))
  have hn : jac Prod.fst (slicePressure A) x ≠ 0 := by rwa [(coord _ _).1]
  obtain ⟨γ, hc⟩ := exists_levelCurve contDiffAt_fst hp hn
  refine ⟨γ, hc, ?_, ?_⟩
  · simpa only [atFixed, (coord _ _).1, (coord _ _).2, Formula.isobarSlope] using
      hc.rate differentiableAt_snd differentiableAt_fst (hp.differentiableAt one_ne_zero) hn
  · rw [← cp_formula h hv]
    exact hc.rate hd differentiableAt_fst (hp.differentiableAt one_ne_zero) hn

theorem bulk_formula (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0)
    (hc : cv A x ≠ 0) :
    isentropic A x = Formula.bulkS (isothermal A x) (cp A x) (cv A x) := by
  rw [cv_formula h] at hc
  have hs := right_ne_zero_of_mul hc
  have ht := left_ne_zero_of_mul hc
  unfold isentropic atFixed Formula.bulkS isothermal
  rw [(coord _ _).2, cp_formula h hv, cv_formula h]
  change -x.2 * ((dT (slicePressure A) x * dV (sliceEntropy A) x -
    dV (slicePressure A) x * dT (sliceEntropy A) x) / _) = _
  rw [maxwell h]
  unfold Formula.heatP
  field_simp
  ring

theorem throttle_formula (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0)
    (hc : cp A x ≠ 0) :
    jt A x = Formula.jouleThomson x.1 x.2
      (Formula.isobarSlope (dT (slicePressure A) x) (dV (slicePressure A) x)) (cp A x) := by
  have hj : jac (slicePressure A) (enthalpy A) x = -(cp A x * dV (slicePressure A) x) := by
    unfold cp atFixed
    rw [(coord _ _).1, div_mul_cancel₀ _ hv]
    unfold jac
    ring
  unfold jt atFixed Formula.jouleThomson Formula.isobarSlope
  rw [(coord _ _).1, hj, (enthalpy_partials h).2]
  field_simp
  ring

theorem expansion_formula (hv : dV (slicePressure A) x ≠ 0) (hx : x.2 ≠ 0) :
    expansion A x * isothermal A x = dT (slicePressure A) x := by
  unfold expansion isothermal atFixed
  rw [(coord _ _).1, (coord _ _).2]
  field_simp

/-! ## Restriction to a fixed inventory and local thermodynamic paths -/

variable {n : ℕ} {N : Fin n → ℝ} {F : State n → ℝ}

def fixed (N : Fin n → ℝ) (z : Plane) : State n := (z.1, z.2, N)

theorem fixed_regular (h : ContDiffAt ℝ 2 F (fixed N x)) :
    ContDiffAt ℝ 2 (F ∘ fixed N) x :=
  h.comp x (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

theorem fixed_partials (h : DifferentiableAt ℝ F (fixed N x)) :
    slicePressure (F ∘ fixed N) x = TH03.pressure F (fixed N x) ∧
    sliceEntropy (F ∘ fixed N) x = TH03.entropy F (fixed N x) := by
  have hd : DifferentiableAt ℝ (fixed N) x :=
    differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const N))
  have dir (v : Plane) : fderiv ℝ (fixed N) x v = (v.1,v.2,0) := by
    have hD := (differentiableAt_fst (𝕜 := ℝ) (p := x)).hasFDerivAt.prodMk
      ((differentiableAt_snd (𝕜 := ℝ) (p := x)).hasFDerivAt.prodMk
        (differentiableAt_const (𝕜 := ℝ) (x := x) N).hasFDerivAt)
    unfold fixed
    rw [hD.fderiv]
    simp [fderiv_fst, fderiv_snd]
  simp only [slicePressure, sliceEntropy, dV, dT, TH03.pressure, TH03.entropy,
    partialAlong, fderiv_comp x h hd, ContinuousLinearMap.comp_apply, dir, eV, eT, and_self]

theorem heat_capacity_gap (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0)
    (hx : x.2 ≠ 0) :
    cp A x = cv A x + x.1 * x.2 * expansion A x ^ 2 * isothermal A x := by
  rw [cp_formula h hv]
  unfold expansion isothermal atFixed Formula.heatP
  rw [(coord _ _).1, (coord _ _).2]
  field_simp
  ring

theorem enthalpy_regular (h : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 1 (enthalpy A) x :=
  ((h.of_le (m := 1) (by norm_num)).add
    (contDiffAt_fst.mul (regular h).1)).add (contDiffAt_snd.mul (regular h).2)

/-- Through a regular state there is a local isenthalp with T'(p) = μJT. -/
theorem throttle_curve (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0)
    (hc : cp A x ≠ 0) :
    ∃ γ, LevelCurve (slicePressure A) (enthalpy A) x γ ∧
      HasDerivAt (Prod.fst ∘ γ) (Formula.jouleThomson x.1 x.2
        (Formula.isobarSlope (dT (slicePressure A) x) (dV (slicePressure A) x)) (cp A x))
        (slicePressure A x) := by
  have hj : jac (slicePressure A) (enthalpy A) x = -(cp A x * dV (slicePressure A) x) := by
    unfold cp atFixed
    rw [(coord _ _).1, div_mul_cancel₀ _ hv]
    unfold jac
    ring
  rw [← throttle_formula h hv hc]
  exact exists_constrained_derivative differentiableAt_fst (regular h).2 (enthalpy_regular h)
    (by rw [hj]; exact neg_ne_zero.mpr (mul_ne_zero hc hv))

def density (mass : ℝ) (z : Plane) := mass / z.2

/-- The true constrained derivative with respect to mass density gives sound speed squared.
Use the total mass in kg for total V, or kg/mol if the inventory is one mole. -/
theorem sound_curve (h : ContDiffAt ℝ 2 A x) (hv : dV (slicePressure A) x ≠ 0)
    (hc : cv A x ≠ 0) {mass : ℝ} (hm : 0 < mass) (hx : 0 < x.2) :
    ∃ γ, LevelCurve (density mass) (sliceEntropy A) x γ ∧
      HasDerivAt (slicePressure A ∘ γ)
        (Formula.soundSq x.2 (Formula.bulkS (isothermal A x) (cp A x) (cv A x)) mass)
        (density mass x) := by
  have hs : dT (sliceEntropy A) x ≠ 0 := by
    rw [cv_formula h] at hc
    exact right_ne_zero_of_mul hc
  have hr : ContDiffAt ℝ 1 (density mass) x := contDiffAt_const.fun_div contDiffAt_snd hx.ne'
  have hd := (hr.differentiableAt one_ne_zero).hasFDerivAt
  have rt : dT (density mass) x = 0 := by
    have h1 := hasDerivAt_id' x.1
    have h2 := hasDerivAt_const x.1 x.2
    have eq := (hd.comp_hasDerivAt_of_eq x.1 (h1.prodMk h2) rfl).unique
      (hasDerivAt_const x.1 (mass / x.2))
    exact eq
  have rv : dV (density mass) x = -(mass / x.2 ^ 2) := by
    have h1 := hasDerivAt_const x.2 x.1
    have h2 := hasDerivAt_id' x.2
    have eq := (hd.comp_hasDerivAt_of_eq x.2 (h1.prodMk h2) rfl).unique
      ((hasDerivAt_const x.2 mass).fun_div h2 hx.ne')
    simpa [dV, partialAlong, neg_div] using eq
  have hj : jac (density mass) (sliceEntropy A) x = mass * dT (sliceEntropy A) x / x.2 ^ 2 := by
    change dT (density mass) x * dV (sliceEntropy A) x - dV (density mass) x * dT (sliceEntropy A) x = _
    rw [rt, rv]
    ring
  have hn : jac (density mass) (sliceEntropy A) x ≠ 0 := by
    rw [hj]
    exact div_ne_zero (mul_ne_zero hm.ne' hs) (pow_ne_zero _ hx.ne')
  obtain ⟨γ, hg, hp⟩ := exists_constrained_derivative
    ((regular h).2.differentiableAt one_ne_zero) hr (regular h).1 hn
  refine ⟨γ, hg, ?_⟩
  rw [← bulk_formula h hv hc]
  convert hp using 1
  unfold Formula.soundSq isentropic atFixed
  rw [(coord _ _).2, hj]
  field_simp

/-- Volume response at fixed temperature or entropy, according to the choice of `held`. -/
def compressibility (A held : Field2) (z : Plane) :=
  -atFixed Prod.snd (slicePressure A) held z / z.2

theorem compressibility_mul_bulk {held : Field2} (hx : x.2 ≠ 0)
    (hp : jac (slicePressure A) held x ≠ 0) (hv : jac Prod.snd held x ≠ 0) :
    compressibility A held x * (-x.2 * atFixed (slicePressure A) Prod.snd held x) = 1 := by
  unfold compressibility
  rw [← reciprocal hv hp]
  field_simp

theorem isothermal_reciprocal (hx : x.2 ≠ 0) (hp : dV (slicePressure A) x ≠ 0) :
    compressibility A Prod.fst x * isothermal A x = 1 := by
  have hj : jac (slicePressure A) Prod.fst x ≠ 0 := by
    rw [jac_swap, (coord _ _).1]
    exact neg_ne_zero.mpr hp
  have hv : jac Prod.snd Prod.fst x = -1 := by
    simp [jac, partialAlong, fderiv_fst, fderiv_snd]
  have he : atFixed (slicePressure A) Prod.snd Prod.fst x = dV (slicePressure A) x := by
    rw [atFixed, jac_swap (slicePressure A), (coord _ _).1, hv]
    ring
  unfold isothermal
  rw [← he]
  exact compressibility_mul_bulk hx hj (by rw [hv]; norm_num)

theorem isentropic_reciprocal (hx : x.2 ≠ 0)
    (hp : jac (slicePressure A) (sliceEntropy A) x ≠ 0)
    (hv : jac Prod.snd (sliceEntropy A) x ≠ 0) :
    compressibility A (sliceEntropy A) x * isentropic A x = 1 :=
  compressibility_mul_bulk hx hp hv

end LeanSAFT.TH02
