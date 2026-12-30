module

public import LeanSAFT.Gibbs
public import LeanSAFT.Coexistence
import Mathlib.Analysis.Calculus.DerivativeTest

public section

namespace LeanSAFT.SoftSAFT

/-- A positive-density branch that covers a pressure interval with strictly positive slope. -/
structure PressureBranch (t m pLo pHi rLo rHi : ℝ) : Prop where
  density_pos : 0 < rLo
  ordered : rLo ≤ rHi
  contact : ∀ r ∈ Set.Icc rLo rHi, 0 < Chain.contact t (m * r)
  slope : ∀ r ∈ Set.Icc rLo rHi, 0 < deriv (pressure t m) r
  lower : pressure t m rLo ≤ pLo
  upper : pHi ≤ pressure t m rHi

namespace PressureBranch

variable {t m pLo pHi rLo rHi : ℝ}

theorem exists_root (h : PressureBranch t m pLo pHi rLo rHi) (p : ℝ)
    (hp : p ∈ Set.Icc pLo pHi) : ∃ r ∈ Set.Icc rLo rHi, pressure t m r = p :=
  exists_density_in_bracket t m p rLo rHi h.ordered h.contact
    (h.lower.trans hp.1) (hp.2.trans h.upper)

theorem strictMonoOn (h : PressureBranch t m pLo pHi rLo rHi) :
    StrictMonoOn (pressure t m) (Set.Icc rLo rHi) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r hr => (pressure_hasDerivAt t m r (h.contact r hr)).continuousAt.continuousWithinAt)
    (fun r hr => h.slope r (interior_subset hr))

private theorem asBranch (h : PressureBranch t m pLo pHi rLo rHi) :
    Coexistence.Branch (pressure t m) pLo pHi rLo rHi :=
  ⟨h.density_pos, h.ordered,
    (fun r hr => (pressure_hasDerivAt t m r (h.contact r hr)).continuousAt.continuousWithinAt),
    h.strictMonoOn, h.lower, h.upper⟩

private noncomputable def helmholtz (t m : ℝ) (r : ℝ) : ℝ :=
  Real.log r + alpha t m r

private theorem gibbsDerivative (h : PressureBranch t m pLo pHi rLo rHi) (ht : 0 < t) :
    Coexistence.GibbsDerivativeOn t (pressure t m) (helmholtz t m) rLo rHi :=
  fun p r hr =>
    gibbsAtPressure_hasDerivAt t m p r ht.ne' (h.density_pos.trans_le hr.1).ne' (h.contact r hr)

noncomputable def density (h : PressureBranch t m pLo pHi rLo rHi) (p : ℝ) : ℝ :=
  h.asBranch.density p

theorem density_spec (h : PressureBranch t m pLo pHi rLo rHi) {p : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) : h.density p ∈ Set.Icc rLo rHi ∧ pressure t m (h.density p) = p :=
  h.asBranch.density_spec hp

noncomputable def gibbs (h : PressureBranch t m pLo pHi rLo rHi) (p : ℝ) : ℝ :=
  h.asBranch.gibbs t (helmholtz t m) p

theorem gibbs_eq_of_root (h : PressureBranch t m pLo pHi rLo rHi) {p r : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hr : r ∈ Set.Icc rLo rHi) (hRoot : pressure t m r = p) :
    h.gibbs p = gibbsAtPressure t m p r :=
  h.asBranch.gibbs_eq_of_root hp hr hRoot

/-- The pressure root minimizes the fixed-pressure Gibbs potential on its density branch. -/
theorem isMinOn_gibbs (h : PressureBranch t m pLo pHi rLo rHi) (ht : 0 < t)
    {p : ℝ} (hp : p ∈ Set.Icc pLo pHi) :
    IsMinOn (gibbsAtPressure t m p) (Set.Icc rLo rHi) (h.density p) :=
  h.asBranch.isMinOn_gibbs ht (h.gibbsDerivative ht) hp

/-- Bounds on the branch Gibbs increment from evaluating at the two minimizing densities. -/
theorem gibbs_change_bounds (h : PressureBranch t m pLo pHi rLo rHi) (ht : 0 < t)
    {p q : ℝ} (hp : p ∈ Set.Icc pLo pHi) (hq : q ∈ Set.Icc pLo pHi) :
    (q - p) / (t * h.density q) ≤ h.gibbs q - h.gibbs p ∧
      h.gibbs q - h.gibbs p ≤ (q - p) / (t * h.density p) :=
  h.asBranch.gibbs_change_bounds ht (h.gibbsDerivative ht) hp hq

theorem gibbs_continuousOn (h : PressureBranch t m pLo pHi rLo rHi) (ht : 0 < t) :
    ContinuousOn h.gibbs (Set.Icc pLo pHi) :=
  h.asBranch.gibbs_continuousOn ht (h.gibbsDerivative ht)

end PressureBranch

/-- The vapor-minus-liquid Gibbs gap increases because the vapor volume exceeds the liquid volume. -/
theorem gibbsGap_strictMonoOn {t m pLo pHi vLo vHi lLo lHi : ℝ}
    (hv : PressureBranch t m pLo pHi vLo vHi) (hl : PressureBranch t m pLo pHi lLo lHi)
    (ht : 0 < t) (hSep : vHi < lLo) :
    StrictMonoOn (fun p => hv.gibbs p - hl.gibbs p) (Set.Icc pLo pHi) :=
  Coexistence.gibbsGap_strictMonoOn hv.asBranch hl.asBranch
    (hv.gibbsDerivative ht) (hl.gibbsDerivative ht) ht hSep

/-- A certified Gibbs-gap sign change gives a unique coexistence pressure for these branches. -/
theorem existsUnique_coexistence {t m pLo pHi vLo vHi lLo lHi : ℝ}
    (hv : PressureBranch t m pLo pHi vLo vHi) (hl : PressureBranch t m pLo pHi lLo lHi)
    (ht : 0 < t) (hOrdered : pLo ≤ pHi) (hSep : vHi < lLo)
    (hLo : hv.gibbs pLo ≤ hl.gibbs pLo) (hHi : hl.gibbs pHi ≤ hv.gibbs pHi) :
    ∃! p, p ∈ Set.Icc pLo pHi ∧
      ∃ v ∈ Set.Icc vLo vHi, ∃ l ∈ Set.Icc lLo lHi,
        pressure t m v = p ∧ pressure t m l = p ∧
          gibbsAtPressure t m p v = gibbsAtPressure t m p l :=
  Coexistence.existsUnique_coexistence hv.asBranch hl.asBranch
    (hv.gibbsDerivative ht) (hl.gibbsDerivative ht) ht hOrdered hSep hLo hHi

end LeanSAFT.SoftSAFT
