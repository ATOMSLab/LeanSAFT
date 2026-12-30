module

public import LeanSAFT.AssociatingSoftSAFT
import all LeanSAFT.Association
import LeanSAFT.BracketChecker
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure ethanol two-branch coexistence at 310.523 K

Ethanol parameters come from [Pàmies, Table 4.10](https://tesisenred.net/bitstream/handle/10803/8522/thesis_Josep_Pamies.pdf?isAllowed=y&sequence=1).
The model uses the [Johnson–Zollweg–Gubbins monomer correlation](https://doi.org/10.1080/00268979300100411),
the raw [Johnson–Müller–Gubbins contact fit](https://doi.org/10.1021/j100076a028),
and the symmetric two-site Blas–Vega association term as encoded in IsmailThermoEngine.
The Julia benchmark uses the same coefficient convention, with crossover off.

All state variables in the specification are real numbers. The reduced temperature is
`T* = k_B T_phys / epsilon = 1.3225`. Reduced molecular density is `r = N sigma³ / V`,
where `N` is the number of molecules and `V` is the volume. The reference, contact, and association
fits take reduced segment density `m*r`, where `m = 1.740` is the segment count.
Pressure is reduced as `p* = p_phys sigma³ / epsilon`. The Gibbs potential is divided
by `k_B T_phys` per molecule, up to a common density-independent term.
Here `sigma = 3.635 Å`, `epsilon/k_B = 234.8 K`, `epsilon_HB/k_B = 3387 K`,
and the bonding volume is `kappa = 2641 Å³`.

The certificate covers the stated pressure bracket and the two density windows.
The numerical checker uses exact rational estimates and absolute error tolerances.
-/

public section

namespace LeanSAFT.EthanolSaturation

open SoftSAFT SoftSAFT.BracketChecker

set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

local notation "T" => (1.3225 : ℝ)
local notation "M" => (1.74 : ℝ)
local notation "S" => Association.couplingScale Real.exp Real.pi T (3387 / 234.8) (2641 / 3.635 ^ 3)
local notation "P" => AssociatingSoftSAFT.pressure T M S
local notation "H" => AssociatingSoftSAFT.helmholtz T M S
local notation "G" => Coexistence.potential T H
local notation "K" => Association.coupling T M S
local notation "K₁" => Association.couplingSlope T M S
local notation "K₂" => AssociatingSoftSAFT.couplingCurvature T M S
local notation "D" => fun r : ℝ => Real.sqrt (1 + 4 * K r)
local notation "X" => fun r : ℝ => Association.siteFraction Real.sqrt (K r)
local notation "g" => fun r : ℝ => Chain.contact T (M * r)
local notation "pLowerValue" => 0.000230
local notation "pUpperValue" => 0.000231
local notation "vaporLower" => 0.000179347361
local notation "vaporUpper" => 0.000180151081
local notation "liquidLower" => 0.48726457
local notation "liquidUpper" => 0.48726461

local notation "pLow" => (pLowerValue : ℝ)
local notation "pHigh" => (pUpperValue : ℝ)

/-- The pressure and phase densities belong to the certified windows, both phases
    have the stated pressure, and their reduced Gibbs energies agree. -/
@[expose] def TwoBranchCoexistenceAt (pressure vaporDensity liquidDensity : ℝ) : Prop :=
  pressure ∈ Set.Icc pLow pHigh ∧
    vaporDensity ∈ Set.Icc vaporLower vaporUpper ∧
    liquidDensity ∈ Set.Icc liquidLower liquidUpper ∧
    P vaporDensity = pressure ∧ P liquidDensity = pressure ∧
    G pressure vaporDensity = G pressure liquidDensity

/-- A numerical estimate recorded as exact decimals, with absolute tolerances in reduced units. -/
structure Proposal where
  pressure : ℚ
  vaporDensity : ℚ
  liquidDensity : ℚ
  pressureTolerance : ℚ
  vaporDensityTolerance : ℚ
  liquidDensityTolerance : ℚ

private def toleranceCovers (estimate tolerance lower upper : ℚ) : Bool :=
  decide (estimate - tolerance ≤ lower ∧ upper ≤ estimate + tolerance)

/-- Test that the certified windows fit inside the tolerances of the proposed point. -/
def checkProposal (proposal : Proposal) : Bool :=
  toleranceCovers proposal.pressure proposal.pressureTolerance pLowerValue pUpperValue &&
    (toleranceCovers proposal.vaporDensity proposal.vaporDensityTolerance vaporLower vaporUpper &&
      toleranceCovers proposal.liquidDensity proposal.liquidDensityTolerance liquidLower liquidUpper)

/-- There is a unique pressure for the two branches, and every exact coexistence
    state in the windows lies within the proposed absolute error tolerances. -/
@[expose] def ProposalSpec (proposal : Proposal) : Prop :=
  (∃! pressure, ∃ vaporDensity liquidDensity,
    TwoBranchCoexistenceAt pressure vaporDensity liquidDensity) ∧
  ∀ pressure vaporDensity liquidDensity,
    TwoBranchCoexistenceAt pressure vaporDensity liquidDensity →
    |pressure - (proposal.pressure : ℝ)| ≤ (proposal.pressureTolerance : ℝ) ∧
    |vaporDensity - (proposal.vaporDensity : ℝ)| ≤ (proposal.vaporDensityTolerance : ℝ) ∧
    |liquidDensity - (proposal.liquidDensity : ℝ)| ≤ (proposal.liquidDensityTolerance : ℝ)

private theorem sqrt_exact : Real.sqrt T = 1.15 := by
  have h : Real.sqrt T ∈ Set.Icc 1.15 1.15 :=
    sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_antisymm h.2 h.1

private theorem sqrt_bounds : Real.sqrt T ∈ Set.Icc 1.15 1.15 := by
  rw [sqrt_exact]
  exact ⟨le_rfl, le_rfl⟩

private theorem scale_bounds : S ∈ Set.Icc 37712271.6936 37712271.6939 := by
  have hExp : Real.exp ((3387 / 234.8 / T) / 4) ∈
      Set.Icc 15.284682010795 15.284682010805 := by
    check_damping
  have hPow : Real.exp ((3387 / 234.8 / T) / 4) ^ 4 = Real.exp (3387 / 234.8 / T) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPi : Real.pi ∈ Set.Icc 3.14159265358979323846 3.14159265358979323847 :=
    ⟨Real.pi_gt_d20.le, Real.pi_lt_d20.le⟩
  unfold Association.couplingScale
  rw [← hPow]
  generalize hE : Real.exp ((3387 / 234.8 / T) / 4) = e at hExp ⊢
  generalize hP : Real.pi = pi at hPi ⊢
  clear hE hP
  norm_num at hExp hPi
  simp only [← Set.mem_Icc] at hExp hPi
  norm_num
  all_goals dyadic_interval +kernel [prec := 96]

private theorem rad_mem {r kl kh dl dh : ℝ} (hk : K r ∈ Set.Icc kl kh)
    (hl : 0 ≤ dl) (hh : 0 ≤ dh) (hl' : dl ^ 2 ≤ 1 + 4 * kl) (hh' : 1 + 4 * kh ≤ dh ^ 2) :
    D r ∈ Set.Icc dl dh :=
  sqrt_mem hl hh (by linarith only [hl', hk.1]) (by linarith only [hh', hk.2])

private theorem fraction_mem {r dl dh xl xh : ℝ} (hd : D r ∈ Set.Icc dl dh)
    (hl : 0 ≤ xl) (hh : 0 ≤ xh) (hxl : xl * (1 + dh) ≤ 2) (hxh : 2 ≤ xh * (1 + dl)) :
    X r ∈ Set.Icc xl xh := by
  have hDen : 0 < 1 + D r := by
    dsimp only
    linarith [Real.sqrt_nonneg (1 + 4 * K r)]
  refine ⟨(le_div_iff₀ hDen).mpr ?_, (div_le_iff₀ hDen).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hd.2 1) hl).trans hxl
  · exact hxh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hd.1 1) hh)

-- Multiply by positive contact and association factors before bounding the pressure tests.
private noncomputable def residual (p r x : ℝ) : ℝ :=
  bracketResidual T M p r - T * r ^ 2 * x ^ 2 * K₁ r * g r

private noncomputable def slope (r x rad : ℝ) : ℝ :=
  rad * bracketSlope T M r - T * (g r) ^ 2 *
    (rad * (2 * r * x ^ 2 * K₁ r + r ^ 2 * x ^ 2 * K₂ r) - 2 * r ^ 2 * x ^ 3 * (K₁ r) ^ 2)

private theorem residual_eq (p r : ℝ) (hg : 0 < g r) :
    residual p r (X r) = (P r - p) * g r := by
  unfold residual
  rw [bracketResidual_eq _ _ _ _ hg]
  unfold AssociatingSoftSAFT.pressure Association.pressure Association.pressureFromAlphaSlope
    Association.alphaSlopeFromCoupling
  ring

private theorem pressure_deriv {r : ℝ} (hg : 0 < g r) (hk : 0 ≤ K r) :
    HasDerivAt P (SoftSAFT.pressureSlope T M r +
      AssociatingSoftSAFT.associationPressureSlope T r (X r) (D r) (K₁ r) (K₂ r)) r :=
  (SoftSAFT.pressure_hasDerivAt T M r hg).fun_add
    (AssociatingSoftSAFT.associationPressure_hasDerivAt T M S r hk)

private theorem slope_pos {r : ℝ} (hg : 0 < g r) (hk : 0 ≤ K r)
    (h : 0 < slope r (X r) (D r)) : 0 < deriv P r := by
  have hd : 0 < D r := Real.sqrt_pos.2 (by linarith)
  have hEq : slope r (X r) (D r) = deriv P r * (D r * (g r) ^ 2) := by
    unfold slope
    rw [bracketSlope_eq _ _ _ hg, (pressure_deriv hg hk).deriv]
    unfold AssociatingSoftSAFT.associationPressureSlope
    field_simp [hd.ne']
    ring
  rw [hEq] at h
  exact (mul_pos_iff_of_pos_right (mul_pos hd (pow_pos hg 2))).mp h

local macro "normalize_association" : tactic => `(tactic| (
  norm_num [residual, slope, Association.coupling, Association.couplingFromIntegral,
    Association.couplingSlope, Association.couplingSlopeFromIntegral,
    Association.bondingIntegral, Association.integralFromCoefficients,
    Association.bondingIntegralSlope, Association.integralSlopeFromCoefficients,
    AssociatingSoftSAFT.couplingCurvature, AssociatingSoftSAFT.bondingIntegralCurvature,
    Association.bondingCoefficients, SoftSAFT.seriesSlope, JZG.densitySeries,
    Chain.contactDerivative, Chain.differentiatedCoefficients]
  all_goals simp only [div_eq_mul_inv]
  all_goals norm_num))

private theorem log2_bounds : Real.log 2 ∈ Set.Icc 0.69314718055 0.69314718057 := by
  check_log_interval from (show (2 : ℝ) ∈ Set.Icc 2 2 by norm_num [Set.mem_Icc])

private theorem log_scale {r : ℝ} (hr : 0 < r) :
    Real.log r = Real.log (128 * r) - 7 * Real.log 2 := by
  rw [Real.log_mul (by norm_num : (128 : ℝ) ≠ 0) hr.ne']
  rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
  push_cast
  ring

private theorem make_branch {lo hi a b : ℝ} (hPos : 0 < lo) (hOrd : lo ≤ hi)
    (hContact : ∀ r ∈ Set.Icc lo hi, 0 < g r)
    (hDomain : hi ≤ 0.90 / M)
    (hSlope : ∀ r ∈ Set.Icc lo hi, 0 < slope r (X r) (D r))
    (hLo : residual a lo (X lo) ≤ 0) (hHi : 0 ≤ residual b hi (X hi)) :
    Coexistence.Branch P a b lo hi := by
  have hDeriv : ∀ r ∈ Set.Icc lo hi, HasDerivAt P (deriv P r) r := by
    intro r hr
    exact (pressure_deriv (hContact r hr)
      (Association.ethanol_coupling_nonneg ⟨(hPos.trans_le hr.1).le, hr.2.trans hDomain⟩)).differentiableAt.hasDerivAt
  have hCont : ContinuousOn P (Set.Icc lo hi) := fun r hr =>
    (hDeriv r hr).continuousAt.continuousWithinAt
  refine ⟨hPos, hOrd, hCont, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
    intro r hr
    have hin := interior_subset hr
    exact slope_pos (hContact r hin)
      (Association.ethanol_coupling_nonneg ⟨(hPos.trans_le hin.1).le, hin.2.trans hDomain⟩)
      (hSlope r hin)
  · rw [residual_eq _ _ (hContact lo ⟨le_rfl, hOrd⟩)] at hLo
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hLo (hContact lo ⟨le_rfl, hOrd⟩))
  · rw [residual_eq _ _ (hContact hi ⟨hOrd, le_rfl⟩)] at hHi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hHi (hContact hi ⟨hOrd, le_rfl⟩))

private theorem vlow_damp_0 : Real.exp (-(3 * (M * vaporLower) ^ 2)) ∈
    Set.Icc 0.99999970784745719 0.99999970784745920 := by
  check_damping

private theorem vlow_damp_1 : Real.exp (-(3 * (M * 0.000179347392) ^ 2)) ∈
    Set.Icc 0.99999970784735619 0.99999970784735820 := by
  check_damping

private theorem vlow_damping {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179347392) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970784735619 0.99999970784745920 :=
  damping_mem_on (by norm_num) (by norm_num) hr vlow_damp_0 vlow_damp_1

private theorem vhigh_damp_0 : Real.exp (-(3 * (M * 0.000180151050) ^ 2)) ∈
    Set.Icc 0.99999970522321071 0.99999970522321272 := by
  check_damping

private theorem vhigh_damp_1 : Real.exp (-(3 * (M * vaporUpper) ^ 2)) ∈
    Set.Icc 0.99999970522310926 0.99999970522311127 := by
  check_damping

private theorem vhigh_damping {r : ℝ} (hr : r ∈ Set.Icc 0.000180151050 vaporUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970522310926 0.99999970522321272 :=
  damping_mem_on (by norm_num) (by norm_num) hr vhigh_damp_0 vhigh_damp_1

private theorem vwide_damping {r : ℝ} (hr : r ∈ Set.Icc vaporLower vaporUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970522310926 0.99999970784745920 :=
  damping_mem_on (by norm_num) (by norm_num) hr vlow_damp_0 vhigh_damp_1

private theorem lwide_damp_0 : Real.exp (-(3 * (M * liquidLower) ^ 2)) ∈
    Set.Icc 0.11572949087015806 0.11572949087036008 := by
  check_damping

private theorem lwide_damp_1 : Real.exp (-(3 * (M * liquidUpper) ^ 2)) ∈
    Set.Icc 0.11572944989519640 0.11572944989539842 := by
  check_damping

private theorem lwide_damping {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.11572944989519640 0.11572949087036008 :=
  damping_mem_on (by norm_num) (by norm_num) hr lwide_damp_0 lwide_damp_1

private theorem vlow_site {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179347392) :
    D r ∈ Set.Icc 1.05850846174972 1.05850847271254 ∧ X r ∈ Set.Icc 0.971577249504417 0.971577254679062 := by
  have hK : K r ∈ Set.Icc 0.0301100409 0.0301100467 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05850846174972) (dh := 1.05850847271254)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem vhigh_site {r : ℝ} (hr : r ∈ Set.Icc 0.000180151050 vaporUpper) :
    D r ∈ Set.Icc 1.05876340794144 1.05876341890161 ∧ X r ∈ Set.Icc 0.971456934603310 0.971456939775423 := by
  have hK : K r ∈ Set.Icc 0.0302449885 0.0302449943 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05876340794144) (dh := 1.05876341890161)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem vwide_site {r : ℝ} (hr : r ∈ Set.Icc vaporLower vaporUpper) :
    D r ∈ Set.Icc 1.05850819552603 1.05876380746805 ∧ X r ∈ Set.Icc 0.971456751252718 0.971577380331650 := by
  have hK : K r ∈ Set.Icc 0.0301099 0.0302452 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05850819552603) (dh := 1.05876380746805)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem lwide_site {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper) :
    D r ∈ Set.Icc 29.41766816047598 29.41771575088925 ∧ X r ∈ Set.Icc 0.065751156870990 0.065751259743337 := by
  have hK : K r ∈ Set.Icc 216.0998 216.1005 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.41766816047598) (dh := 29.41771575088925)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem llo_site {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidLower) :
    D r ∈ Set.Icc 29.41768917029144 29.41768917369476 ∧ X r ∈ Set.Icc 0.065751214320499 0.065751214328255 := by
  have hK : K r ∈ Set.Icc 216.10010903 216.10010908 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.41768917029144) (dh := 29.41768917369476)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem lhi_site {r : ℝ} (hr : r ∈ Set.Icc liquidUpper liquidUpper) :
    D r ∈ Set.Icc 29.41769376888478 29.41769377228809 ∧ X r ∈ Set.Icc 0.065751204380130 0.065751204387886 := by
  have hK : K r ∈ Set.Icc 216.10017667 216.10017672 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.41769376888478) (dh := 29.41769377228809)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem vlow_endpoint_0 : residual pLow vaporLower (X vaporLower) ≤ 0 := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vlow_damp_0
  have hX := (vlow_site (r := vaporLower) (by norm_num [Set.mem_Icc])).2
  generalize h : X vaporLower = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem vlow_endpoint_1 : 0 ≤ residual pLow 0.000179347392 (X 0.000179347392) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vlow_damp_1
  have hX := (vlow_site (r := 0.000179347392) (by norm_num [Set.mem_Icc])).2
  generalize h : X 0.000179347392 = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem vhigh_endpoint_0 : residual pHigh 0.000180151050 (X 0.000180151050) ≤ 0 := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vhigh_damp_0
  have hX := (vhigh_site (r := 0.000180151050) (by norm_num [Set.mem_Icc])).2
  generalize h : X 0.000180151050 = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem vhigh_endpoint_1 : 0 ≤ residual pHigh vaporUpper (X vaporUpper) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vhigh_damp_1
  have hX := (vhigh_site (r := vaporUpper) (by norm_num [Set.mem_Icc])).2
  generalize h : X vaporUpper = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem lwide_endpoint_0 : residual pLow liquidLower (X liquidLower) ≤ 0 := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := lwide_damp_0
  have hX := (llo_site (r := liquidLower) (by norm_num [Set.mem_Icc])).2
  generalize h : X liquidLower = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem lwide_endpoint_1 : 0 ≤ residual pHigh liquidUpper (X liquidUpper) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := lwide_damp_1
  have hX := (lhi_site (r := liquidUpper) (by norm_num [Set.mem_Icc])).2
  generalize h : X liquidUpper = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem vwide_slope {r : ℝ} (hr : r ∈ Set.Icc vaporLower vaporUpper) :
    0 < slope r (X r) (D r) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vwide_damping hr
  obtain ⟨hD, hX⟩ := vwide_site hr
  generalize hx : X r = x at hX ⊢
  generalize hd : D r = rad at hD ⊢
  change JZG.damping Real.exp (M * r) ∈ _ at hDamp
  unfold slope bracketSlope
  generalize hDamping : JZG.damping Real.exp (M * r) = damp at hDamp ⊢
  generalize hS : S = scale at hScale ⊢
  clear hx hd hDamping hS
  norm_num at hScale hSqrt hDamp hX hD hr
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX hD hr
  normalize_association
  check_eos_interval

private theorem lwide_slope {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper) :
    0 < slope r (X r) (D r) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := lwide_damping hr
  obtain ⟨hD, hX⟩ := lwide_site hr
  generalize hx : X r = x at hX ⊢
  generalize hd : D r = rad at hD ⊢
  change JZG.damping Real.exp (M * r) ∈ _ at hDamp
  unfold slope bracketSlope
  generalize hDamping : JZG.damping Real.exp (M * r) = damp at hDamp ⊢
  generalize hS : S = scale at hScale ⊢
  clear hx hd hDamping hS
  norm_num at hScale hSqrt hDamp hX hD hr
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX hD hr
  normalize_association
  check_eos_interval

private theorem vlow_branch : Coexistence.Branch P pLow pLow vaporLower 0.000179347392 := by
  refine make_branch (by norm_num) (by norm_num) ?_ (by norm_num) ?_ vlow_endpoint_0 vlow_endpoint_1
  · intro r hr
    check_eos_interval
  · intro r hr
    exact vwide_slope ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

private theorem vhigh_branch : Coexistence.Branch P pHigh pHigh 0.000180151050 vaporUpper := by
  refine make_branch (by norm_num) (by norm_num) ?_ (by norm_num) ?_ vhigh_endpoint_0 vhigh_endpoint_1
  · intro r hr
    check_eos_interval
  · intro r hr
    exact vwide_slope ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

private theorem vwide_branch : Coexistence.Branch P pLow pHigh vaporLower vaporUpper := by
  refine make_branch (by norm_num) (by norm_num) ?_ (by norm_num) ?_ vlow_endpoint_0 vhigh_endpoint_1
  · intro r hr
    check_eos_interval
  · intro r hr
    exact vwide_slope hr

private theorem lwide_branch : Coexistence.Branch P pLow pHigh liquidLower liquidUpper := by
  refine make_branch (by norm_num) (by norm_num) ?_ (by norm_num) ?_ lwide_endpoint_0 lwide_endpoint_1
  · intro r hr
    check_eos_interval
  · intro r hr
    exact lwide_slope hr

private theorem vlow_gibbs {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179347392) :
    G pLow r ∈ Set.Icc (-7.6879) (-7.6873) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < vaporLower).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-8.62618610) (-8.62618586) := by
    have hArg : 128 * r ∈ Set.Icc (128 * vaporLower) (128 * 0.000179347392) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (128 * r) ∈ Set.Icc (-3.77415583) (-3.77415561) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log2_bounds.2],
      by linarith only [hScaled.2, log2_bounds.1]⟩
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.00017573 1.00017594 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.00017566 0.00017597 := by
    check_log_interval from hContact
  have hDamp := vlow_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-0.001975) (-0.001774) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hX := (vlow_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-0.0288349) (-0.0288340) := by
    check_log_interval from hX
  have hPV : pLow / (T * r) ∈ Set.Icc 0.96969929 0.96969951 := by
    have hDen : 0 < T * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold Coexistence.potential AssociatingSoftSAFT.helmholtz AssociatingSoftSAFT.alpha
    Association.alpha Association.alphaFromSiteFraction
  exact ⟨by linarith only [hLog.1, hAlpha.1, hLogX.1, hX.2, hPV.1],
    by linarith only [hLog.2, hAlpha.2, hLogX.2, hX.1, hPV.2]⟩

private theorem vhigh_gibbs {r : ℝ} (hr : r ∈ Set.Icc 0.000180151050 vaporUpper) :
    G pHigh r ∈ Set.Icc (-7.6837) (-7.6831) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.000180151050).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-8.62171493) (-8.62171469) := by
    have hArg : 128 * r ∈ Set.Icc (128 * 0.000180151050) (128 * vaporUpper) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (128 * r) ∈ Set.Icc (-3.76968465) (-3.76968443) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log2_bounds.2],
      by linarith only [hScaled.2, log2_bounds.1]⟩
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.00017651 1.00017672 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.00017645 0.00017676 := by
    check_log_interval from hContact
  have hDamp := vhigh_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-0.001983) (-0.001782) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hX := (vhigh_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-0.0289588) (-0.0289579) := by
    check_log_interval from hX
  have hPV : pHigh / (T * r) ∈ Set.Icc 0.96957055 0.96957077 := by
    have hDen : 0 < T * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold Coexistence.potential AssociatingSoftSAFT.helmholtz AssociatingSoftSAFT.alpha
    Association.alpha Association.alphaFromSiteFraction
  exact ⟨by linarith only [hLog.1, hAlpha.1, hLogX.1, hX.2, hPV.1],
    by linarith only [hLog.2, hAlpha.2, hLogX.2, hX.1, hPV.2]⟩

private theorem lwide_gibbs {r p : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper)
    (hp : p ∈ Set.Icc pLow pHigh) :
    G p r ∈ Set.Icc (-7.6862) (-7.6851) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < liquidLower).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-0.71894806) (-0.71894793) := by
    check_log_interval from hr
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.897267 1.897270 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.6404143 0.6404163 := by
    check_log_interval from hContact
  have hDamp := lwide_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-2.4580) (-2.4571) := by
    check_alpha_interval using sqrt_exact, hDamp, hLogContact
  have hX := (lwide_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-2.72188) (-2.72187) := by
    check_log_interval from hX
  have hPV : p / (T * r) ∈ Set.Icc 0.0003568 0.0003586 := by
    have hDen : 0 < T * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2, hp.1]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1, hp.2])⟩
  unfold Coexistence.potential AssociatingSoftSAFT.helmholtz AssociatingSoftSAFT.alpha
    Association.alpha Association.alphaFromSiteFraction
  exact ⟨by linarith only [hLog.1, hAlpha.1, hLogX.1, hX.2, hPV.1],
    by linarith only [hLog.2, hAlpha.2, hLogX.2, hX.1, hPV.2]⟩

private theorem gibbs_derivative {lo hi : ℝ} (hLo : 0 < lo) (hHi : hi ≤ 0.90 / M)
    (hg : ∀ r ∈ Set.Icc lo hi, 0 < g r) : Coexistence.GibbsDerivativeOn T P H lo hi := by
  intro p r hr
  have hPos := hLo.trans_le hr.1
  exact AssociatingSoftSAFT.potential_hasDerivAt T M S p r (by norm_num) hPos.ne' (hg r hr)
    (Association.ethanol_coupling_nonneg ⟨hPos.le, hr.2.trans hHi⟩)

/-- One coexistence pressure at 310.523 K for the stated vapor and liquid windows. -/
theorem saturation_pressure :
    ∃! p, p ∈ Set.Icc pLow pHigh ∧
      ∃ v ∈ Set.Icc vaporLower vaporUpper, ∃ l ∈ Set.Icc liquidLower liquidUpper,
        P v = p ∧ P l = p ∧ G p v = G p l := by
  have hpLo : pLow ∈ Set.Icc pLow pHigh := by norm_num [Set.mem_Icc]
  have hpHi : pHigh ∈ Set.Icc pLow pHigh := by norm_num [Set.mem_Icc]
  refine Coexistence.existsUnique_coexistence vwide_branch lwide_branch ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · apply gibbs_derivative (by norm_num) (by norm_num)
    intro r hr
    check_eos_interval
  · apply gibbs_derivative (by norm_num) (by norm_num)
    intro r hr
    check_eos_interval
  · obtain ⟨v, hv, hP⟩ := vlow_branch.exists_root pLow ⟨le_rfl, le_rfl⟩
    have hIn : v ∈ Set.Icc (vaporLower : ℝ) vaporUpper := ⟨hv.1, by linarith only [hv.2]⟩
    rw [vwide_branch.gibbs_eq_of_root (t := T) (A := H) hpLo hIn hP]
    have hV := vlow_gibbs hv
    obtain ⟨hl, hPL⟩ := lwide_branch.density_spec hpLo
    have hL := lwide_gibbs hl hpLo
    rw [lwide_branch.gibbs_eq_of_root (t := T) (A := H) hpLo hl hPL]
    linarith only [hV.2, hL.1]
  · obtain ⟨v, hv, hP⟩ := vhigh_branch.exists_root pHigh ⟨le_rfl, le_rfl⟩
    have hIn : v ∈ Set.Icc (vaporLower : ℝ) vaporUpper := ⟨by linarith only [hv.1], hv.2⟩
    rw [vwide_branch.gibbs_eq_of_root (t := T) (A := H) hpHi hIn hP]
    have hV := vhigh_gibbs hv
    obtain ⟨hl, hPL⟩ := lwide_branch.density_spec hpHi
    have hL := lwide_gibbs hl hpHi
    rw [lwide_branch.gibbs_eq_of_root (t := T) (A := H) hpHi hl hPL]
    linarith only [hL.2, hV.1]

/-- The existing pressure certificate expressed using the named coexistence specification. -/
theorem existsUnique_twoBranchCoexistence_pressure :
    ∃! pressure, ∃ vaporDensity liquidDensity,
      TwoBranchCoexistenceAt pressure vaporDensity liquidDensity := by
  refine (existsUnique_congr fun pressure => ?_).mp saturation_pressure
  constructor
  · rintro ⟨hp, v, hv, l, hl, hvP, hlP, hG⟩
    exact ⟨v, l, hp, hv, hl, hvP, hlP, hG⟩
  · rintro ⟨v, l, hp, hv, hl, hvP, hlP, hG⟩
    exact ⟨hp, v, hv, l, hl, hvP, hlP, hG⟩

private theorem error_le_of_toleranceCovers {estimate tolerance lower upper : ℚ} {x : ℝ}
    (h : estimate - tolerance ≤ lower ∧ upper ≤ estimate + tolerance)
    (hx : x ∈ Set.Icc (lower : ℝ) (upper : ℝ)) :
    |x - (estimate : ℝ)| ≤ (tolerance : ℝ) := by
  have hLower : (estimate : ℝ) - (tolerance : ℝ) ≤ (lower : ℝ) := by exact_mod_cast h.1
  have hUpper : (upper : ℝ) ≤ (estimate : ℝ) + (tolerance : ℝ) := by exact_mod_cast h.2
  exact abs_le.mpr ⟨by linarith only [hLower, hx.1], by linarith only [hUpper, hx.2]⟩

/-- A successful rational check certifies the proposed tolerances for exact ethanol coexistence. -/
theorem checkProposal_sound {proposal : Proposal} (checked : checkProposal proposal = true) :
    ProposalSpec proposal := by
  simp only [checkProposal, Bool.and_eq_true, toleranceCovers, decide_eq_true_eq] at checked
  obtain ⟨hp, hv, hl⟩ := checked
  refine ⟨existsUnique_twoBranchCoexistence_pressure, ?_⟩
  intro pressure vaporDensity liquidDensity hState
  obtain ⟨hpIn, hvIn, hlIn, _, _, _⟩ := hState
  exact ⟨error_le_of_toleranceCovers hp (by exact_mod_cast hpIn),
    error_le_of_toleranceCovers hv (by exact_mod_cast hvIn),
    error_le_of_toleranceCovers hl (by exact_mod_cast hlIn)⟩

/-- Decimal output of `benchmarks/ethanol_softsaft.jl`, with tolerances rounded
    outward from the certified windows. -/
def juliaProposal : Proposal where
  pressure := 0.00023046570265228644
  vaporDensity := 0.00017972163066557793
  liquidDensity := 0.48726459100871916
  pressureTolerance := 0.00000054
  vaporDensityTolerance := 0.00000043
  liquidDensityTolerance := 0.000000022

theorem juliaProposal_checked : checkProposal juliaProposal = true := by
  decide +kernel

/-- The recorded Julia proposal meets the exact two-branch coexistence specification. -/
theorem juliaProposal_satisfies_coexistence : ProposalSpec juliaProposal :=
  checkProposal_sound juliaProposal_checked

end LeanSAFT.EthanolSaturation
