module

public import LeanSAFT.Scalar
public import ThermoDerivatives.Reduced
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Pure-fluid conventions and the two-site association term

Use kelvin, mol/m³ and ångström. The coupling K is dimensionless.
One donor and one acceptor can only cross-bond. Rationalizing the physical
root avoids division by K at zero density and at zero bond strength.
-/

@[expose] public section

namespace LeanSAFT.Pure

variable {α : Type}

/-- Molecules per Å³ per mol/m³. -/
def numberScale {α : Type} [RationalLike α] : α := 602214076 / 1000000000000000

/-- Molar gas constant in J/(mol K). -/
def gasConstant {α : Type} [RationalLike α] : α := 8.31446261815324

/-- Stable positive solution for a pure fluid with one site of each type and only cross-bonding. -/
def siteFraction [OfNat α 1] [OfNat α 2] [OfNat α 4] [Add α] [Mul α] [Div α]
    (sqrt : α → α) (k : α) : α :=
  2 / (1 + sqrt (1 + 4 * k))

def alphaFromSiteFraction [OfNat α 1] [OfNat α 2] [Add α] [Sub α] [Mul α]
    (log : α → α) (x : α) : α :=
  2 * log x - x + 1


def association {α : Type} [ScalarLike α] (k : α) :=
  alphaFromSiteFraction ScalarLike.log (siteFraction ScalarLike.sqrt k)

private theorem radical_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < Real.sqrt (1 + 4 * k) :=
  Real.sqrt_pos.2 (by linarith)

theorem siteFraction_spec {k : ℝ} (hk : 0 ≤ k) :
    0 < siteFraction Real.sqrt k ∧ siteFraction Real.sqrt k ≤ 1 ∧
      siteFraction Real.sqrt k + k * siteFraction Real.sqrt k ^ 2 = 1 := by
  have hRad := radical_pos hk
  have hSq := Real.sq_sqrt (show 0 ≤ 1 + 4 * k by linarith)
  have hOne : 1 ≤ Real.sqrt (1 + 4 * k) := by
    by_contra! hlt
    have hProd := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg zero_lt_one hRad.le)
    nlinarith only [hProd, hSq, hk]
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  unfold siteFraction
  refine ⟨div_pos (by norm_num) hDen, (div_le_iff₀ hDen).mpr (by linarith), ?_⟩
  field_simp [hDen.ne']
  nlinarith only [hSq]

/-- On the positive branch, the scalar mass-action equation determines the site fraction. -/
theorem eq_siteFraction {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x)
    (hMass : x + k * x ^ 2 = 1) : x = siteFraction Real.sqrt k := by
  have hRef := siteFraction_spec hk
  have hFactor : 0 < 1 + k * (x + siteFraction Real.sqrt k) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk (add_nonneg hx.le hRef.1.le))
  have hProduct : (x - siteFraction Real.sqrt k) * (1 + k * (x + siteFraction Real.sqrt k)) = 0 := by
    linear_combination hMass - hRef.2.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right hFactor.ne')

/-- The admissible fractions and the two symmetric cross-bonding balances. -/
def PhysicalSites (k : ℝ) (x : ℝ × ℝ) : Prop :=
  (0 < x.1 ∧ x.1 ≤ 1) ∧ (0 < x.2 ∧ x.2 ≤ 1) ∧
    x.1 + k * x.1 * x.2 = 1 ∧ x.2 + k * x.1 * x.2 = 1

/-- A pure symmetric two-site balance has one physical pair, with equal fractions. -/
theorem existsUnique_physical_sites {k : ℝ} (hk : 0 ≤ k) :
    ∃! x, PhysicalSites k x := by
  have h := siteFraction_spec hk
  have hMass : siteFraction Real.sqrt k + k * siteFraction Real.sqrt k *
      siteFraction Real.sqrt k = 1 := by
    linear_combination h.2.2
  refine ⟨(siteFraction Real.sqrt k, siteFraction Real.sqrt k),
    ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.1⟩, hMass, hMass⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, _, hA, hB⟩
  have hab : a = b := by linarith only [hA, hB]
  have haMass : a + k * a ^ 2 = 1 := by
    rw [← hab] at hA
    simpa only [pow_two, mul_assoc] using hA
  have haEq := eq_siteFraction hk ha.1 haMass
  exact Prod.ext haEq (hab.symm.trans haEq)

theorem siteFraction_zero : siteFraction Real.sqrt (0 : ℝ) = 1 := by
  norm_num [siteFraction]

theorem siteFraction_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt (siteFraction Real.sqrt)
      (-(siteFraction Real.sqrt k ^ 2) / Real.sqrt (1 + 4 * k)) k := by
  have hRad := radical_pos hk
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  have hArg : HasDerivAt (fun z : ℝ => 1 + 4 * z) 4 k := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id k).const_mul (4 : ℝ)).const_add 1
  have hRoot := (Real.hasDerivAt_sqrt (show 1 + 4 * k ≠ 0 by linarith)).comp k hArg
  convert (hasDerivAt_const k (2 : ℝ)).fun_div (hRoot.const_add 1) hDen.ne' using 1
  · rfl
  · simp only [Function.comp_apply, zero_mul, zero_sub, siteFraction]
    field_simp [hRad.ne', hDen.ne']
    ring

/-- The derivative of the two-site Helmholtz term with respect to coupling is -X². -/
theorem alphaFromCoupling_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt (fun q => alphaFromSiteFraction Real.log (siteFraction Real.sqrt q))
      (-(siteFraction Real.sqrt k ^ 2)) k := by
  have hX := siteFraction_hasDerivAt hk
  have hLog := (Real.hasDerivAt_log (siteFraction_spec hk).1.ne').comp k hX
  have hRad := radical_pos hk
  have hDen : 0 < 1 + Real.sqrt (1 + 4 * k) := by positivity
  convert ((hLog.const_mul 2).fun_sub hX).add_const 1 using 1
  · rfl
  · unfold siteFraction
    field_simp [hRad.ne', hDen.ne']
    ring


open TH03 (Plane)

/-- The two-site term is smooth at every nonnegative coupling, including zero. -/
theorem assoc_regular {x : Plane} {K : Plane → ℝ} (hk : ContDiffAt ℝ 2 K x) (hn : 0 ≤ K x) :
    ContDiffAt ℝ 2 (fun z => association (K z)) x := by
  have hq : ContDiffAt ℝ 2 (fun z => 1 + 4 * K z) x :=
    contDiffAt_const.add (contDiffAt_const.mul hk)
  have hnq : 1 + 4 * K x ≠ 0 := by positivity
  have hd : 1 + Real.sqrt (1 + 4 * K x) ≠ 0 := by positivity
  have hs : ContDiffAt ℝ 2 (fun z => 2 / (1 + Real.sqrt (1 + 4 * K z))) x :=
    contDiffAt_const.div (contDiffAt_const.add (hq.sqrt hnq)) hd
  have hp : 2 / (1 + Real.sqrt (1 + 4 * K x)) ≠ 0 := by positivity
  exact ((contDiffAt_const.mul (hs.log hp)).sub hs).add contDiffAt_const


end LeanSAFT.Pure
