/- Two-branch Gibbs theorem adapted from the original LeanSAFT soft-SAFT
coexistence argument. Densities are positive and t is the thermal scale RT. -/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace MieCheck.Coexistence

open scoped NNReal

/-- A positive-density window with increasing pressure covering the target pressure interval. -/
structure Branch (P : ℝ → ℝ) (pLo pHi rLo rHi : ℝ) : Prop where
  density_pos : 0 < rLo
  ordered : rLo ≤ rHi
  continuous : ContinuousOn P (Set.Icc rLo rHi)
  strictMonoOn : StrictMonoOn P (Set.Icc rLo rHi)
  lower : P rLo ≤ pLo
  upper : pHi ≤ P rHi

/-- Fixed-pressure Gibbs potential from the density-dependent Helmholtz term `A`. -/
noncomputable def potential (t : ℝ) (A : ℝ → ℝ) (p r : ℝ) : ℝ :=
  A r + p / (t * r)

def GibbsDerivativeOn (t : ℝ) (P A : ℝ → ℝ) (rLo rHi : ℝ) : Prop :=
  ∀ p r : ℝ, r ∈ Set.Icc rLo rHi →
    HasDerivAt (potential t A p) ((P r - p) / (t * r ^ 2)) r

namespace Branch

variable {P A : ℝ → ℝ} {t pLo pHi rLo rHi : ℝ}

theorem exists_root (h : Branch P pLo pHi rLo rHi) (p : ℝ)
    (hp : p ∈ Set.Icc pLo pHi) : ∃ r ∈ Set.Icc rLo rHi, P r = p :=
  intermediate_value_Icc h.ordered h.continuous ⟨h.lower.trans hp.1, hp.2.trans h.upper⟩

noncomputable def density (h : Branch P pLo pHi rLo rHi) (p : ℝ) : ℝ := by
  classical
  exact if hp : p ∈ Set.Icc pLo pHi then Classical.choose (h.exists_root p hp) else rLo

theorem density_spec (h : Branch P pLo pHi rLo rHi) {p : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) : h.density p ∈ Set.Icc rLo rHi ∧ P (h.density p) = p := by
  unfold density
  rw [dite_eq_left hp]
  exact Classical.choose_spec (h.exists_root p hp)

noncomputable def gibbs (h : Branch P pLo pHi rLo rHi) (t : ℝ) (A : ℝ → ℝ) (p : ℝ) : ℝ :=
  potential t A p (h.density p)

theorem gibbs_eq_of_root (h : Branch P pLo pHi rLo rHi) {p r : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hr : r ∈ Set.Icc rLo rHi) (hRoot : P r = p) :
    h.gibbs t A p = potential t A p r := by
  obtain ⟨hIn, hP⟩ := h.density_spec hp
  unfold gibbs
  rw [h.strictMonoOn.injOn hIn hr (hP.trans hRoot.symm)]

/-- The pressure root minimizes the fixed-pressure Gibbs potential on its density branch. -/
theorem isMinOn_gibbs (h : Branch P pLo pHi rLo rHi) (ht : 0 < t)
    (hG : GibbsDerivativeOn t P A rLo rHi)
    {p : ℝ} (hp : p ∈ Set.Icc pLo pHi) :
    IsMinOn (potential t A p) (Set.Icc rLo rHi) (h.density p) := by
  obtain ⟨hd, hP⟩ := h.density_spec hp
  have hDeriv (r : ℝ) (hr : r ∈ Set.Icc rLo rHi) :=
    hG p r hr
  have hLeft : Set.Ioo rLo (h.density p) ⊆ Set.Icc rLo rHi :=
    fun _ hr => ⟨hr.1.le, hr.2.le.trans hd.2⟩
  have hRight : Set.Ioo (h.density p) rHi ⊆ Set.Icc rLo rHi :=
    fun _ hr => ⟨hd.1.trans hr.1.le, hr.2.le⟩
  refine isMinOn_Icc_of_deriv
    (hDeriv _ ⟨le_rfl, h.ordered⟩).continuousAt (hDeriv _ hd).continuousAt
    (hDeriv _ ⟨h.ordered, le_rfl⟩).continuousAt
    (fun r hr => (hDeriv r (hLeft hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => (hDeriv r (hRight hr)).differentiableAt.differentiableWithinAt) ?_ ?_
  · intro r hr
    rw [(hDeriv r (hLeft hr)).deriv, ← hP]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h.strictMonoOn.monotoneOn (hLeft hr) hd hr.2.le)) (by positivity)
  · intro r hr
    rw [(hDeriv r (hRight hr)).deriv, ← hP]
    exact div_nonneg
      (sub_nonneg.mpr (h.strictMonoOn.monotoneOn hd (hRight hr) hr.1.le)) (by positivity)

private theorem gibbs_pressure_change (t : ℝ) (A : ℝ → ℝ) (p q r : ℝ) :
    potential t A q r - potential t A p r = (q - p) / (t * r) := by
  unfold potential
  rw [sub_div]
  ring

/-- Bounds on the branch Gibbs increment from evaluating at the two minimizing densities. -/
theorem gibbs_change_bounds (h : Branch P pLo pHi rLo rHi) (ht : 0 < t)
    (hG : GibbsDerivativeOn t P A rLo rHi)
    {p q : ℝ} (hp : p ∈ Set.Icc pLo pHi) (hq : q ∈ Set.Icc pLo pHi) :
    (q - p) / (t * h.density q) ≤ h.gibbs t A q - h.gibbs t A p ∧
      h.gibbs t A q - h.gibbs t A p ≤ (q - p) / (t * h.density p) := by
  constructor
  · rw [← gibbs_pressure_change t A p q (h.density q)]
    exact sub_le_sub_left (h.isMinOn_gibbs ht hG hp (h.density_spec hq).1) _
  · rw [← gibbs_pressure_change t A p q (h.density p)]
    exact sub_le_sub_right (h.isMinOn_gibbs ht hG hq (h.density_spec hp).1) _

theorem gibbs_continuousOn (h : Branch P pLo pHi rLo rHi) (ht : 0 < t)
    (hG : GibbsDerivativeOn t P A rLo rHi) :
    ContinuousOn (h.gibbs t A) (Set.Icc pLo pHi) := by
  let K : ℝ≥0 := NNReal.mk (t * rLo)⁻¹ (inv_nonneg.mpr (mul_nonneg ht.le h.density_pos.le))
  have hOrdered (p q : ℝ) (hp : p ∈ Set.Icc pLo pHi) (hq : q ∈ Set.Icc pLo pHi) (hpq : p ≤ q) :
      dist (h.gibbs t A q) (h.gibbs t A p) ≤ (K : ℝ) * dist q p := by
    have hChange := h.gibbs_change_bounds ht hG hp hq
    have hdq := h.density_pos.trans_le (h.density_spec hq).1.1
    have hNonneg : 0 ≤ h.gibbs t A q - h.gibbs t A p :=
      (div_nonneg (sub_nonneg.mpr hpq) (mul_nonneg ht.le hdq.le)).trans hChange.1
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hNonneg, abs_of_nonneg (sub_nonneg.mpr hpq)]
    have hBound := div_le_div_of_nonneg_left (sub_nonneg.mpr hpq)
      (mul_pos ht h.density_pos)
      (mul_le_mul_of_nonneg_left (h.density_spec hp).1.1 ht.le)
    simpa only [K, NNReal.coe_mk, div_eq_mul_inv, mul_comm (q - p)] using hChange.2.trans hBound
  have hLip : LipschitzOnWith K (h.gibbs t A) (Set.Icc pLo pHi) :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rcases le_total p q with hPQ | hQP
      · simpa only [dist_comm] using hOrdered p q hp hq hPQ
      · exact hOrdered q p hq hp hQP
  exact hLip.continuousOn

end Branch

/-- The vapor-minus-liquid Gibbs gap increases because the vapor volume exceeds the liquid volume. -/
theorem gibbsGap_strictMonoOn {P A : ℝ → ℝ} {t pLo pHi vLo vHi lLo lHi : ℝ}
    (hv : Branch P pLo pHi vLo vHi) (hl : Branch P pLo pHi lLo lHi)
    (hVG : GibbsDerivativeOn t P A vLo vHi) (hLG : GibbsDerivativeOn t P A lLo lHi)
    (ht : 0 < t) (hSep : vHi < lLo) :
    StrictMonoOn (fun p => hv.gibbs t A p - hl.gibbs t A p) (Set.Icc pLo pHi) := by
  intro p hp q hq hpq
  have hV := (hv.gibbs_change_bounds ht hVG hp hq).1
  have hL := (hl.gibbs_change_bounds ht hLG hp hq).2
  have hDensity : hv.density q < hl.density p :=
    (hv.density_spec hq).1.2.trans_lt (hSep.trans_le (hl.density_spec hp).1.1)
  have hChange : (q - p) / (t * hl.density p) < (q - p) / (t * hv.density q) :=
    div_lt_div_of_pos_left (sub_pos.mpr hpq)
      (mul_pos ht (hv.density_pos.trans_le (hv.density_spec hq).1.1))
      (mul_lt_mul_of_pos_left hDensity ht)
  linarith only [hV, hL, hChange]

/-- A certified Gibbs-gap sign change gives a unique coexistence pressure for these branches. -/
theorem existsUnique_coexistence {P A : ℝ → ℝ} {t pLo pHi vLo vHi lLo lHi : ℝ}
    (hv : Branch P pLo pHi vLo vHi) (hl : Branch P pLo pHi lLo lHi)
    (hVG : GibbsDerivativeOn t P A vLo vHi) (hLG : GibbsDerivativeOn t P A lLo lHi)
    (ht : 0 < t) (hOrdered : pLo ≤ pHi) (hSep : vHi < lLo)
    (hLo : hv.gibbs t A pLo ≤ hl.gibbs t A pLo) (hHi : hl.gibbs t A pHi ≤ hv.gibbs t A pHi) :
    ∃! p, p ∈ Set.Icc pLo pHi ∧
      ∃ v ∈ Set.Icc vLo vHi, ∃ l ∈ Set.Icc lLo lHi,
        P v = p ∧ P l = p ∧
          potential t A p v = potential t A p l := by
  let gap := fun p => hv.gibbs t A p - hl.gibbs t A p
  have hCont : ContinuousOn gap (Set.Icc pLo pHi) :=
    (hv.gibbs_continuousOn ht hVG).sub (hl.gibbs_continuousOn ht hLG)
  obtain ⟨p, hp, hZero⟩ := intermediate_value_Icc hOrdered hCont
    ⟨sub_nonpos.mpr hLo, sub_nonneg.mpr hHi⟩
  obtain ⟨hvIn, hvP⟩ := hv.density_spec hp
  obtain ⟨hlIn, hlP⟩ := hl.density_spec hp
  refine ⟨p, ⟨hp, hv.density p, hvIn, hl.density p, hlIn, hvP, hlP, sub_eq_zero.mp hZero⟩, ?_⟩
  rintro q ⟨hq, v, hvq, l, hlq, hvRoot, hlRoot, hG⟩
  have hqZero : gap q = 0 := by
    change hv.gibbs t A q - hl.gibbs t A q = 0
    rw [hv.gibbs_eq_of_root hq hvq hvRoot, hl.gibbs_eq_of_root hq hlq hlRoot, hG, sub_self]
  exact (gibbsGap_strictMonoOn hv hl hVG hLG ht hSep).injOn hq hp (hqZero.trans hZero.symm)

end MieCheck.Coexistence
