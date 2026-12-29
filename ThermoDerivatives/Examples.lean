module

public import ThermoDerivatives.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # TH-03 examples

An interior ideal-gas state and regular and singular isobars of the reduced van der Waals EOS.
-/

@[expose] public section

noncomputable section
open Filter
open scoped ContDiff Topology
namespace LeanSAFT.TH03

section IdealGas

variable {n : ℕ} (k : ℝ) (Λ : Fin n → ℝ → ℝ)

/-- Extensive ideal term from TH-02 with ρ xᵢ = Nᵢ/V. -/
def ideal (x : State n) :=
  ∑ i, x.2.2 i * k * x.1 * (Real.log (x.2.2 i / x.2.1 * (Λ i x.1) ^ 3) - 1)

theorem ideal_smooth (x : State n) (hV : 0 < x.2.1) (hN : ∀ i, 0 < x.2.2 i)
    (hΛ : ∀ i, ContDiffAt ℝ 2 (Λ i) x.1) (hpos : ∀ i, 0 < Λ i x.1) :
    ContDiffAt ℝ 2 (ideal k Λ) x := by
  unfold ideal
  apply ContDiffAt.sum
  intro i _
  have hn : ContDiffAt ℝ 2 (fun y : State n => y.2.2 i) x := by fun_prop
  have hv : ContDiffAt ℝ 2 (fun y : State n => y.2.1) x := by fun_prop
  have hl : ContDiffAt ℝ 2 (fun y : State n => Λ i y.1) x :=
    (hΛ i).comp x contDiffAt_fst
  have hp := mul_pos (div_pos (hN i) hV) (pow_pos (hpos i) 3)
  exact ((hn.mul contDiffAt_const).mul contDiffAt_fst).mul
    ((((hn.div hv hV.ne').mul (hl.pow 3)).log hp.ne').sub contDiffAt_const)

theorem ideal_muV (x : State n) (hV : 0 < x.2.1) (hN : ∀ i, 0 < x.2.2 i)
    (hΛ : ∀ i, ContDiffAt ℝ 2 (Λ i) x.1) (hpos : ∀ i, 0 < Λ i x.1) (i : Fin n) :
    partialAlong eV (mu (ideal k Λ) i) x = -partialAlong (eN i) (pressure (ideal k Λ)) x :=
  maxwell_muV (ideal_smooth k Λ x hV hN hΛ hpos) i

end IdealGas

namespace VanDerWaals

/- Reduced temperature and molar volume, with critical scales equal to one.
   P = 8T/(3V - 1) - 3/V². We work above the excluded volume V = 1/3. -/
def P (x : Plane) := 8 * x.1 / (3 * x.2 - 1) - 3 / x.2 ^ 2
def PT (x : Plane) := 8 / (3 * x.2 - 1)
def PV (x : Plane) := -(24 * x.1) / (3 * x.2 - 1)^2 + 6 / x.2^3

theorem smooth {x : Plane} (hv : 1 < 3 * x.2) : ContDiffAt ℝ 1 P x := by
  have hd : 3 * x.2 - 1 ≠ 0 := (sub_pos.mpr hv).ne'
  have hz : x.2 ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have ht : ContDiffAt ℝ 1 (@Prod.fst ℝ ℝ) x := contDiffAt_fst
  have hw : ContDiffAt ℝ 1 (@Prod.snd ℝ ℝ) x := contDiffAt_snd
  unfold P
  exact ((contDiffAt_const.mul ht).fun_div
    ((contDiffAt_const.mul hw).sub contDiffAt_const) hd).sub
    (contDiffAt_const.fun_div (hw.pow 2) (pow_ne_zero 2 hz))

/-- Differentiate the two terms of the EOS on an arbitrary state path. -/
theorem path_rate {T V : ℝ → ℝ} {t a b : ℝ}
    (ht : HasDerivAt T a t) (hv : HasDerivAt V b t) (hok : 1 < 3 * V t) :
    HasDerivAt (fun s => P (T s, V s))
      (PT (T t,V t) * a + PV (T t,V t) * b) t := by
  have hd : 3 * V t - 1 ≠ 0 := (sub_pos.mpr hok).ne'
  have hz : V t ≠ 0 := by intro h; rw [h] at hok; norm_num at hok
  have h1 := (ht.const_mul 8).fun_div ((hv.const_mul 3).sub_const 1) hd
  have h2 := (hasDerivAt_const t (3 : ℝ)).fun_div (hv.fun_pow 2) (pow_ne_zero 2 hz)
  have he : PT (T t, V t) * a + PV (T t, V t) * b =
      (8*a * (3*V t-1) - 8*T t * (3*b)) / (3*V t-1)^2 -
      (0 * V t^2 - 3 * ((↑(2 : ℕ) : ℝ) * V t^(2-1 : ℕ) * b)) / (V t^2)^2 := by
    norm_num [PT, PV]
    field_simp
    ring
  rw [he]
  exact h1.fun_sub h2

theorem pressure_partials {x : Plane} (hv : 1 < 3 * x.2) :
    partialAlong (1,0) P x = PT x ∧ partialAlong (0,1) P x = PV x := by
  have hd := ((smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have t1 := hasDerivAt_id' x.1
  have v1 := hasDerivAt_id' x.2
  have t0 := hasDerivAt_const x.2 x.1
  have v0 := hasDerivAt_const x.1 x.2
  constructor
  · have eq := (hd.comp_hasDerivAt_of_eq x.1 (t1.prodMk v0) rfl).unique (path_rate t1 v0 hv)
    simpa [partialAlong] using eq
  · have eq := (hd.comp_hasDerivAt_of_eq x.2 (t0.prodMk v1) rfl).unique (path_rate t0 v1 hv)
    simpa [partialAlong] using eq

theorem isobar_jac {x : Plane} (hv : 1 < 3 * x.2) :
    jac Prod.fst P x = PV x ∧ jac Prod.snd P x = -PT x := by
  obtain ⟨ht, hw⟩ := pressure_partials hv
  unfold jac
  rw [ht, hw]
  simp [partialAlong, fderiv_fst, fderiv_snd]

/-- An isobar on a mechanically stable branch, with exact reduced expansion slope. -/
theorem isobar {x : Plane} (hv : 1 < 3 * x.2) (hs : PV x < 0) :
    ∃ γ, LevelCurve Prod.fst P x γ ∧
      HasDerivAt (Prod.snd ∘ γ) (-PT x / PV x) x.1 := by
  obtain ⟨hj, hk⟩ := isobar_jac hv
  have hn : jac Prod.fst P x ≠ 0 := by rw [hj]; exact hs.ne
  obtain ⟨γ, hc, hd⟩ := exists_constrained_derivative
    (f := Prod.snd) differentiableAt_snd contDiffAt_fst (smooth hv) hn
  exact ⟨γ, hc, by simpa only [atFixed, hj, hk] using hd⟩

/-- At Tᵣ = 3/2, Vᵣ = 2, the local isobar has Pᵣ = 33/20.
Its reduced volume derivative is 160/69 and reduced expansivity is 80/69. -/
theorem expansion_example :
    ∃ γ : ℝ → Plane, LevelCurve Prod.fst P (3/2, 2) γ ∧
      (∀ᶠ t in 𝓝 (3/2 : ℝ), (γ t).1 = t ∧ P (γ t) = 33/20 ∧
        0 < t ∧ 1 < 3 * (γ t).2) ∧
      HasDerivAt (Prod.snd ∘ γ) (160/69) (3/2) ∧
      deriv (Prod.snd ∘ γ) (3/2) / (γ (3/2)).2 = 80/69 := by
  obtain ⟨γ, hc, hd⟩ := isobar (x := (3/2, 2)) (by norm_num) (by norm_num [PV])
  have hbase : γ (3/2) = (3/2, 2) := hc.through
  have hvel : HasDerivAt (Prod.snd ∘ γ) (160/69) (3/2) := by
    norm_num [PT, PV] at hd
    exact hd
  refine ⟨γ, hc, ?_, hvel, ?_⟩
  · have hcont : ContinuousAt (fun t => 3 * (γ t).2) (3/2 : ℝ) :=
      continuousAt_const.mul hc.regular.continuousAt.snd
    have hvol := hcont.eventually (lt_mem_nhds (a := (1 : ℝ)) (by norm_num [hbase]))
    have ht : ∀ᶠ t in 𝓝 (3/2 : ℝ), 0 < t := lt_mem_nhds (by norm_num)
    have hl : ∀ᶠ t in 𝓝 (3/2 : ℝ), (γ t).1 = t ∧ P (γ t) = P (3/2, 2) := hc.level
    filter_upwards [hl, ht, hvol] with t ht' hp hb
    exact ⟨ht'.1, ht'.2.trans (by norm_num [P]), hp, hb⟩
  · rw [hvel.deriv, hbase]
    norm_num

/-- At the critical state the isobar cannot be a differentiable graph V(T)
with a finite slope. This does not exclude an isobar parametrized by volume. -/
theorem critical_obstruction (V : ℝ → ℝ) (hv : V 1 = 1)
    (hc : ∀ᶠ t in 𝓝 (1 : ℝ), P (t, V t) = 1) : ¬ DifferentiableAt ℝ V 1 := by
  intro hd
  have hr := path_rate (hasDerivAt_id' (1 : ℝ)) hd.hasDerivAt (by rw [hv]; norm_num)
  have hz : HasDerivAt (fun t => P (t, V t)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hc
  have bad := hr.unique hz
  norm_num [PT, PV, hv] at bad

end VanDerWaals

end LeanSAFT.TH03
