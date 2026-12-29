module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# TH-03 · Local calculus for a Helmholtz energy

Coordinates are temperature, volume and a finite vector of species amounts.
Amounts may be moles or particles provided A and its derivatives use consistent units.
No equation of state or global smoothness hypothesis is required.
-/

@[expose] public section

noncomputable section
open scoped ContDiff
namespace LeanSAFT.TH03

section Directions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}

/-- Evaluate the Fréchet derivative in a fixed direction. -/
def partialAlong (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

theorem partial_regular {m : ℕ∞ω} (hf : ContDiffAt ℝ (m + 1) f x) (v : E) :
    ContDiffAt ℝ m (partialAlong v f) x :=
  hf.fderiv_right_succ.clm_apply contDiffAt_const

theorem partial_commute (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    partialAlong w (partialAlong v f) x = partialAlong v (partialAlong w f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have calcD (a b : E) :
      partialAlong b (partialAlong a f) x = fderiv ℝ (fderiv ℝ f) x b a := by
    unfold partialAlong
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [calcD, calcD]
  exact (hf.isSymmSndFDerivAt (by simp)) w v

theorem partial_neg (v : E) :
    partialAlong v (fun y => -f y) x = -partialAlong v f x := by
  simp [partialAlong]
end Directions

abbrev State (n : ℕ) := ℝ × ℝ × (Fin n → ℝ)
variable {n : ℕ}

def eT : State n := (1, 0, 0)
def eV : State n := (0, 1, 0)
def eN (i : Fin n) : State n := (0, 0, Pi.single i 1)

def pressure (A : State n → ℝ) (x : State n) := -partialAlong eV A x
def entropy (A : State n → ℝ) (x : State n) := -partialAlong eT A x
def mu (A : State n → ℝ) (i : Fin n) := partialAlong (eN i) A

variable {A : State n → ℝ} {x : State n}

/-- The species contribution is a sum over independently varying amounts. -/
theorem total_differential (hA : DifferentiableAt ℝ A x) (t v : ℝ) (z : Fin n → ℝ) :
    HasFDerivAt A (fderiv ℝ A x) x ∧
    fderiv ℝ A x (t, v, z) =
      -entropy A x * t - pressure A x * v + ∑ i, mu A i x * z i := by
  refine ⟨hA.hasFDerivAt, ?_⟩
  have dec : (t, v, z) = t • eT + v • eV + ∑ i, z i • eN i := by
    ext i <;> simp [eT, eV, eN, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, mul_ite]
  rw [dec, map_add, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, entropy, pressure, mu, partialAlong, neg_neg,
    mul_neg, sub_neg_eq_add, mul_comm]

theorem maxwell_SV (hA : ContDiffAt ℝ 2 A x) :
    partialAlong eV (entropy A) x = partialAlong eT (pressure A) x := by
  unfold entropy pressure
  rw [partial_neg, partial_neg, partial_commute hA]

theorem maxwell_muV (hA : ContDiffAt ℝ 2 A x) (i : Fin n) :
    partialAlong eV (mu A i) x = -partialAlong (eN i) (pressure A) x := by
  unfold mu pressure
  rw [partial_neg, neg_neg, partial_commute hA]

theorem maxwell_muN (hA : ContDiffAt ℝ 2 A x) (i j : Fin n) :
    partialAlong (eN j) (mu A i) x = partialAlong (eN i) (mu A j) x :=
  partial_commute hA _ _

theorem maxwell_muT (hA : ContDiffAt ℝ 2 A x) (i : Fin n) :
    partialAlong eT (mu A i) x = -partialAlong (eN i) (entropy A) x := by
  unfold mu entropy
  rw [partial_neg, neg_neg, partial_commute hA]

section Constrained
/- A two-coordinate slice. The order of coordinates fixes the determinant sign. -/
abbrev Plane := ℝ × ℝ

def jac (f g : Plane → ℝ) (p : Plane) : ℝ :=
  partialAlong (1, 0) f p * partialAlong (0, 1) g p -
  partialAlong (0, 1) f p * partialAlong (1, 0) g p

/-- Use this quotient only with a proof of a nonzero denominator. -/
def atFixed (f g h : Plane → ℝ) (p : Plane) : ℝ := jac f h p / jac g h p

variable {f g h : Plane → ℝ} {p : Plane}

theorem jac_swap (f g : Plane → ℝ) (p : Plane) : jac f g p = -jac g f p := by
  unfold jac
  ring

theorem cyclic (hgh : jac g h p ≠ 0) (hhf : jac h f p ≠ 0) (hfg : jac f g p ≠ 0) :
    atFixed f g h p * atFixed g h f p * atFixed h f g p = -1 := by
  unfold atFixed
  rw [jac_swap f h, jac_swap g f, jac_swap h g]
  field_simp

private theorem expand_plane (f : Plane → ℝ) (p v : Plane) :
    fderiv ℝ f p v = v.1 * partialAlong (1, 0) f p + v.2 * partialAlong (0, 1) f p := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Along a supplied curve with g as parameter and stationary h, df/dg is
the Jacobian ratio. The local existence theorem below supplies this curve. -/
theorem along_curve {γ : ℝ → Plane} {t : ℝ} {v : Plane}
    (hc : HasDerivAt γ v t)
    (hf : DifferentiableAt ℝ f (γ t)) (hg : DifferentiableAt ℝ g (γ t))
    (hh : DifferentiableAt ℝ h (γ t))
    (hg1 : HasDerivAt (g ∘ γ) 1 t) (hh0 : HasDerivAt (h ∘ γ) 0 t)
    (hne : jac g h (γ t) ≠ 0) :
    HasDerivAt (f ∘ γ) (atFixed f g h (γ t)) t := by
  have gv : fderiv ℝ g (γ t) v = 1 :=
    (hg.hasFDerivAt.comp_hasDerivAt t hc).unique hg1
  have hv : fderiv ℝ h (γ t) v = 0 :=
    (hh.hasFDerivAt.comp_hasDerivAt t hc).unique hh0
  have det : fderiv ℝ f (γ t) v * jac g h (γ t) =
      fderiv ℝ g (γ t) v * jac f h (γ t) - fderiv ℝ h (γ t) v * jac f g (γ t) := by
    rw [expand_plane f, expand_plane g, expand_plane h]
    unfold jac
    ring
  rw [gv, hv, one_mul, zero_mul, sub_zero] at det
  rw [atFixed, ← (eq_div_iff hne).2 det]
  exact hf.hasFDerivAt.comp_hasDerivAt t hc
end Constrained

open Filter
open scoped Topology

section Slices
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : X → Y → ℝ} {p : X × Y}

/-- Genuine partial derivatives of a curried function, with the other
argument held fixed. The directions can themselves be amount vectors. -/
def firstPart (F : X → Y → ℝ) (u : X) (z : X × Y) :=
  fderiv ℝ (fun x => F x z.2) z.1 u

def secondPart (F : X → Y → ℝ) (v : Y) (z : X × Y) :=
  fderiv ℝ (F z.1) z.2 v

private theorem slices_eq (h : DifferentiableAt ℝ (Function.uncurry F) p)
    (u : X) (v : Y) :
    firstPart F u p = partialAlong (u,0) (Function.uncurry F) p ∧
    secondPart F v p = partialAlong (0,v) (Function.uncurry F) p := by
  have hl := h.hasFDerivAt.comp (f := fun x : X => (x, p.2)) p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  have hr := h.hasFDerivAt.comp (f := fun y : Y => (p.1, y)) p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  exact ⟨congrArg (fun L : X →L[ℝ] ℝ => L u) hl.fderiv,
    congrArg (fun L : Y →L[ℝ] ℝ => L v) hr.fderiv⟩

private theorem slices_near {m : ℕ∞ω} (hf : ContDiffAt ℝ (m+1) (Function.uncurry F) p)
    (u : X) (v : Y) :
    (firstPart F u =ᶠ[𝓝 p] partialAlong (u,0) (Function.uncurry F)) ∧
    (secondPart F v =ᶠ[𝓝 p] partialAlong (0,v) (Function.uncurry F)) := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry F) p := hf.of_le (by exact le_add_self)
  have h := (h1.eventually (by simp)).mono fun _ hq =>
    slices_eq (F := F) (hq.differentiableAt one_ne_zero) u v
  exact ⟨h.mono fun _ a => a.1, h.mono fun _ a => a.2⟩

theorem slices_regular {m : ℕ∞ω} (hf : ContDiffAt ℝ (m+1) (Function.uncurry F) p)
    (u : X) (v : Y) : ContDiffAt ℝ m (firstPart F u) p ∧ ContDiffAt ℝ m (secondPart F v) p := by
  obtain ⟨hl, hr⟩ := slices_near hf u v
  exact ⟨(partial_regular hf (u,0)).congr_of_eventuallyEq hl,
    (partial_regular hf (0,v)).congr_of_eventuallyEq hr⟩

theorem curried_commute (hf : ContDiffAt ℝ 2 (Function.uncurry F) p)
    (u : X) (v : Y) :
    fderiv ℝ (fun x => fderiv ℝ (F x) p.2 v) p.1 u =
    fderiv ℝ (fun y => fderiv ℝ (fun x => F x y) p.1 u) p.2 v := by
  have h2 : ContDiffAt ℝ (1+1 : ℕ∞ω) (Function.uncurry F) p := hf
  obtain ⟨hl, hr⟩ := slices_near h2 u v
  obtain ⟨cl, cr⟩ := slices_regular h2 u v
  have a := (cr.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun x : X => (x, p.2)) p.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  have b := (cl.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun y : Y => (p.1, y)) p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  calc
    _ = fderiv ℝ (secondPart F v) p (u,0) :=
      congrArg (fun L : X →L[ℝ] ℝ => L u) a.fderiv
    _ = fderiv ℝ (firstPart F u) p (0,v) := by
      rw [hr.fderiv_eq, hl.fderiv_eq]
      exact partial_commute hf (0,v) (u,0)
    _ = _ := (congrArg (fun L : Y →L[ℝ] ℝ => L v) b.fderiv).symm

theorem scalar_commute {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x,y)) :
    deriv (fun t => deriv (f t) y) x = deriv (fun w => deriv (fun t => f t w) x) y :=
  curried_commute hf 1 1

end Slices

section LocalCurve
variable {f g h : Plane → ℝ} {p : Plane}

/-- A C¹ germ on the h-level through p, parametrized by g. The last clause
gives uniqueness among states in a neighborhood of p on this same level. -/
structure LevelCurve (g h : Plane → ℝ) (p : Plane) (γ : ℝ → Plane) : Prop where
  through : γ (g p) = p
  regular : ContDiffAt ℝ 1 γ (g p)
  level : ∀ᶠ t in 𝓝 (g p), g (γ t) = t ∧ h (γ t) = h p
  local_unique : ∀ᶠ q in 𝓝 p, h q = h p → γ (g q) = q

/-- The two rows of the derivative have an explicit inverse when J(g,h) ≠ 0. -/
private theorem coordinate_equiv (hne : jac g h p ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, (L : Plane →L[ℝ] Plane) =
      (fderiv ℝ g p).prod (fderiv ℝ h p) := by
  let D := (fderiv ℝ g p).prod (fderiv ℝ h p)
  let inv : Plane → Plane := fun z =>
    ((partialAlong (0,1) h p * z.1 - partialAlong (0,1) g p * z.2) / jac g h p,
     (partialAlong (1,0) g p * z.2 - partialAlong (1,0) h p * z.1) / jac g h p)
  have left : Function.LeftInverse inv D := by
    intro z
    change inv (fderiv ℝ g p z, fderiv ℝ h p z) = z
    rw [expand_plane g, expand_plane h]
    apply Prod.ext <;> simp only [inv] <;> apply (div_eq_iff hne).2 <;> unfold jac <;> ring
  have right : Function.RightInverse inv D := by
    intro z
    change (fderiv ℝ g p (inv z), fderiv ℝ h p (inv z)) = z
    rw [expand_plane g, expand_plane h]
    apply Prod.ext <;> simp only [inv] <;> field_simp <;> unfold jac <;> ring
  let L : Plane ≃L[ℝ] Plane :=
    { D with
      invFun := inv
      left_inv := left
      right_inv := right
      continuous_invFun := by unfold inv; fun_prop }
  exact ⟨L, rfl⟩

/-- Construct the curve via local inversion of q ↦ (g q,h q).
Only the functions g,h and the base state are inputs. -/
theorem exists_levelCurve (hg : ContDiffAt ℝ 1 g p) (hh : ContDiffAt ℝ 1 h p)
    (hne : jac g h p ≠ 0) : ∃ γ, LevelCurve g h p γ := by
  obtain ⟨L, hL⟩ := coordinate_equiv hne
  let F := fun q => (g q, h q)
  have hc : ContDiffAt ℝ 1 F p := hg.prodMk hh
  have hd : HasFDerivAt F (L : Plane →L[ℝ] Plane) p := by
    rw [hL]
    exact (hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hc.hasStrictFDerivAt' hd one_ne_zero
  let k := hc.localInverse hd one_ne_zero
  let line := fun t : ℝ => (t, h p)
  have hl : ContDiffAt ℝ 1 line (g p) := contDiffAt_id.prodMk contDiffAt_const
  have hk : ContDiffAt ℝ 1 k (line (g p)) := hc.to_localInverse hd one_ne_zero
  refine ⟨k ∘ line, hc.localInverse_apply_image hd one_ne_zero, hk.comp _ hl, ?_, ?_⟩
  · have hright : ∀ᶠ y in 𝓝 (line (g p)), F (k y) = y := hs.eventually_right_inverse
    filter_upwards [hl.continuousAt.eventually hright] with t ht
    exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  · have hleft : ∀ᶠ q in 𝓝 p, k (F q) = q := hs.eventually_left_inverse
    filter_upwards [hleft] with q hq
    intro he
    change k (g q, h p) = q
    rw [← he]
    exact hq

theorem LevelCurve.rate {γ : ℝ → Plane} (hc : LevelCurve g h p γ)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hh : DifferentiableAt ℝ h p) (hne : jac g h p ≠ 0) :
    HasDerivAt (f ∘ γ) (atFixed f g h p) (g p) := by
  have h1 : HasDerivAt (g ∘ γ) 1 (g p) :=
    (hasDerivAt_id (g p)).congr_of_eventuallyEq (hc.level.mono fun _ a => a.1)
  have h0 : HasDerivAt (h ∘ γ) 0 (g p) :=
    (hasDerivAt_const (g p) (h p)).congr_of_eventuallyEq (hc.level.mono fun _ a => a.2)
  have hd := (hc.regular.differentiableAt one_ne_zero).hasDerivAt
  have hr := along_curve hd (f := f) (by rwa [hc.through]) (by rwa [hc.through])
    (by rwa [hc.through]) h1 h0 (by rwa [hc.through])
  rwa [hc.through] at hr

theorem exists_constrained_derivative (hf : DifferentiableAt ℝ f p)
    (hg : ContDiffAt ℝ 1 g p) (hh : ContDiffAt ℝ 1 h p) (hne : jac g h p ≠ 0) :
    ∃ γ, LevelCurve g h p γ ∧ HasDerivAt (f ∘ γ) (atFixed f g h p) (g p) := by
  obtain ⟨γ, hc⟩ := exists_levelCurve hg hh hne
  exact ⟨γ, hc, hc.rate hf (hg.differentiableAt one_ne_zero)
    (hh.differentiableAt one_ne_zero) hne⟩

theorem reciprocal (hfh : jac f h p ≠ 0) (hgh : jac g h p ≠ 0) :
    atFixed f g h p * atFixed g f h p = 1 := by
  unfold atFixed
  field_simp

theorem chain_atFixed {k : Plane → ℝ} (hgh : jac g h p ≠ 0) (hkh : jac k h p ≠ 0) :
    atFixed f g h p * atFixed g k h p = atFixed f k h p := by
  unfold atFixed
  field_simp

theorem fixed_second (f : Plane → ℝ) (p : Plane) :
    atFixed f Prod.fst Prod.snd p = partialAlong (1,0) f p := by
  simp [atFixed, jac, partialAlong, fderiv_fst, fderiv_snd]

end LocalCurve

end LeanSAFT.TH03
