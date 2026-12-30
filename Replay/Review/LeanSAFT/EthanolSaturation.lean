module

public import LeanSAFT.AssociatingSoftSAFT
import all LeanSAFT.Association
import LeanSAFT.BracketChecker
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure ethanol two-branch coexistence at 310.5 K

Ethanol parameters come from [Pàmies, Table 4.10](https://tesisenred.net/bitstream/handle/10803/8522/thesis_Josep_Pamies.pdf?isAllowed=y&sequence=1).
The model uses the [Johnson–Zollweg–Gubbins monomer correlation](https://doi.org/10.1080/00268979300100411),
the raw [Johnson–Müller–Gubbins contact fit](https://doi.org/10.1021/j100076a028),
and the symmetric two-site Blas–Vega association term as encoded in IsmailThermoEngine.
The Julia benchmark uses the same coefficient convention, with crossover off.

All state variables in the specification are real numbers. The reduced temperature is
`T* = k_B T_phys / epsilon = 3105 / 2348`. Reduced molecular density is `r = N sigma³ / V`,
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

local notation "T" => ((3105 : ℝ) / 2348)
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
local notation "pLowerValue" => 0.0002297
local notation "pUpperValue" => 0.0002307
local notation "vaporLower" => 0.000179123478
local notation "vaporUpper" => 0.000179927300
local notation "liquidLower" => 0.487276976945
local notation "liquidUpper" => 0.487277026546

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

private theorem sqrt_bounds : Real.sqrt T ∈ Set.Icc 1.149957409773516495 1.149957409773516496 := by
  exact sqrt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem scale_bounds : S ∈ Set.Icc 37742754.41633997 37742754.41763998 := by
  have hExp : Real.exp ((3387 / 234.8 / T) / 4) ∈
      Set.Icc 15.287769659848640 15.287769659880641 := by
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

private theorem slope_eq {r : ℝ} (hg : 0 < g r) (hk : 0 ≤ K r) :
    slope r (X r) (D r) = deriv P r * (D r * (g r) ^ 2) := by
  have hd : 0 < D r := Real.sqrt_pos.2 (by linarith)
  unfold slope
  rw [bracketSlope_eq _ _ _ hg, (pressure_deriv hg hk).deriv]
  unfold AssociatingSoftSAFT.associationPressureSlope
  field_simp [hd.ne']
  ring

private theorem slope_pos {r : ℝ} (hg : 0 < g r) (hk : 0 ≤ K r)
    (h : 0 < slope r (X r) (D r)) : 0 < deriv P r := by
  have hd : 0 < D r := Real.sqrt_pos.2 (by linarith)
  rw [slope_eq hg hk] at h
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

private def bondingPolynomial : List ℚ :=
  [1038897259943052566203 / 233428344689786880000000000,
    46303631473633703519 / 23342834468978688000000000,
    3000677827164979189 / 583570861724467200000000,
    -311789826122144610067 / 11671417234489344000000000,
    822661834076763163111 / 23342834468978688000000000]

private theorem bonding_eq (s : ℝ) :
    PolynomialCertificate.eval bondingPolynomial s = Association.bondingIntegral T s := by
  norm_num [bondingPolynomial, PolynomialCertificate.eval, Association.bondingIntegral,
    Association.integralFromCoefficients, Association.bondingCoefficients, JZG.densitySeries]
  ring

private theorem coupling_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (0.90 / M)) :
    0 ≤ K r := by
  have hs : M * r ∈ Set.Icc (0 : ℝ) 0.90 := by
    exact ⟨mul_nonneg (by norm_num) hr.1,
      (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans (by norm_num)⟩
  have hIntegral : 0 < Association.bondingIntegral T (M * r) := by
    rw [← bonding_eq]
    exact PolynomialCertificate.pos_of_transform (a := 0) (b := 0.901)
      (by decide) (by decide +kernel) (by simpa using hs.1) (hs.2.trans_lt (by norm_num))
  exact mul_nonneg (mul_nonneg (by linarith [scale_bounds.1]) hr.1) hIntegral.le

private theorem make_branch {lo hi a b : ℝ} (hPos : 0 < lo) (hOrd : lo ≤ hi)
    (hContact : ∀ r ∈ Set.Icc lo hi, 0 < g r)
    (hDomain : hi ≤ 0.90 / M)
    (hSlope : ∀ r ∈ Set.Icc lo hi, 0 < slope r (X r) (D r))
    (hLo : residual a lo (X lo) ≤ 0) (hHi : 0 ≤ residual b hi (X hi)) :
    Coexistence.Branch P a b lo hi := by
  have hDeriv : ∀ r ∈ Set.Icc lo hi, HasDerivAt P (deriv P r) r := by
    intro r hr
    exact (pressure_deriv (hContact r hr)
      (coupling_nonneg ⟨(hPos.trans_le hr.1).le, hr.2.trans hDomain⟩)).differentiableAt.hasDerivAt
  have hCont : ContinuousOn P (Set.Icc lo hi) := fun r hr =>
    (hDeriv r hr).continuousAt.continuousWithinAt
  refine ⟨hPos, hOrd, hCont, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
    intro r hr
    have hin := interior_subset hr
    exact slope_pos (hContact r hin)
      (coupling_nonneg ⟨(hPos.trans_le hin.1).le, hin.2.trans hDomain⟩)
      (hSlope r hin)
  · rw [residual_eq _ _ (hContact lo ⟨le_rfl, hOrd⟩)] at hLo
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hLo (hContact lo ⟨le_rfl, hOrd⟩))
  · rw [residual_eq _ _ (hContact hi ⟨hOrd, le_rfl⟩)] at hHi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hHi (hContact hi ⟨hOrd, le_rfl⟩))

private theorem vlow_damp_0 : Real.exp (-(3 * (M * vaporLower) ^ 2)) ∈
    Set.Icc 0.99999970857620287 0.99999970857660288 := by
  check_damping

private theorem vlow_damp_1 : Real.exp (-(3 * (M * 0.000179123579) ^ 2)) ∈
    Set.Icc 0.99999970857587423 0.99999970857627424 := by
  check_damping

private theorem vlow_damping {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179123579) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970857587423 0.99999970857660288 :=
  damping_mem_on (by norm_num) (by norm_num) hr vlow_damp_0 vlow_damp_1

private theorem vhigh_damp_0 : Real.exp (-(3 * (M * 0.000179927199) ^ 2)) ∈
    Set.Icc 0.99999970595512038 0.99999970595552039 := by
  check_damping

private theorem vhigh_damp_1 : Real.exp (-(3 * (M * vaporUpper) ^ 2)) ∈
    Set.Icc 0.99999970595479026 0.99999970595519027 := by
  check_damping

private theorem vhigh_damping {r : ℝ} (hr : r ∈ Set.Icc 0.000179927199 vaporUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970595479026 0.99999970595552039 :=
  damping_mem_on (by norm_num) (by norm_num) hr vhigh_damp_0 vhigh_damp_1

private theorem vwide_damping {r : ℝ} (hr : r ∈ Set.Icc vaporLower vaporUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.99999970595479026 0.99999970857660288 :=
  damping_mem_on (by norm_num) (by norm_num) hr vlow_damp_0 vhigh_damp_1

private theorem lwide_damp_0 : Real.exp (-(3 * (M * liquidLower) ^ 2)) ∈
    Set.Icc 0.11571678205199348 0.11571678205239349 := by
  check_damping

private theorem lwide_damp_1 : Real.exp (-(3 * (M * liquidUpper) ^ 2)) ∈
    Set.Icc 0.11571673124630439 0.11571673124670440 := by
  check_damping

private theorem lwide_damping {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.11571673124630439 0.11571678205239349 :=
  damping_mem_on (by norm_num) (by norm_num) hr lwide_damp_0 lwide_damp_1

private theorem vlow_site {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179123579) :
    D r ∈ Set.Icc 1.05847626373430772 1.05847629591555627 ∧ X r ∈ Set.Icc 0.97159243658448266 0.97159245177390529 := by
  have hK : K r ∈ Set.Icc 0.030093000222236 0.030093017253778 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05847626373430772) (dh := 1.05847629591555627)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem vhigh_site {r : ℝ} (hr : r ∈ Set.Icc 0.000179927199 vaporUpper) :
    D r ∈ Set.Icc 1.05873140194783103 1.05873143412137350 ∧ X r ∈ Set.Icc 0.97147202731353686 0.97147204249555855 := by
  have hK : K r ∈ Set.Icc 0.030228045367606 0.030228062399174 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05873140194783103) (dh := 1.05873143412137350)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem vwide_site {r : ℝ} (hr : r ∈ Set.Icc vaporLower vaporUpper) :
    D r ∈ Set.Icc 1.05847626373416790 1.05873143412151329 ∧ X r ∈ Set.Icc 0.97147202731347090 0.97159245177397129 := by
  have hK : K r ∈ Set.Icc 0.030093000222162 0.030228062399248 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 1.05847626373416790) (dh := 1.05873143412151329)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem lwide_site {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper) :
    D r ∈ Set.Icc 29.42873764553750603 29.42875579208265403 ∧ X r ∈ Set.Icc 0.06572730129571465 0.06572734049298850 := by
  have hK : K r ∈ Set.Icc 216.262649852469128 216.262916867509560 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.42873764553750603) (dh := 29.42875579208265403)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem llo_site {r : ℝ} (hr : r ∈ Set.Icc liquidLower liquidLower) :
    D r ∈ Set.Icc 29.42874386019796058 29.42874387293713870 ∧ X r ∈ Set.Icc 0.06572732704154471 0.06572732706906586 := by
  have hK : K r ∈ Set.Icc 216.262741297284820 216.262741484733766 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.42874386019796058) (dh := 29.42874387293713870)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem lhi_site {r : ℝ} (hr : r ∈ Set.Icc liquidUpper liquidUpper) :
    D r ∈ Set.Icc 29.42874956468491051 29.42874957742408644 ∧ X r ∈ Set.Icc 0.06572731471962269 0.06572731474714383 := by
  have hK : K r ∈ Set.Icc 216.262825235235607 216.262825422684557 := by
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [prec := 96]
  have hD := rad_mem hK (dl := 29.42874956468491051) (dh := 29.42874957742408644)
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

private theorem vlow_endpoint_1 : 0 ≤ residual pLow 0.000179123579 (X 0.000179123579) := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vlow_damp_1
  have hX := (vlow_site (r := 0.000179123579) (by norm_num [Set.mem_Icc])).2
  generalize h : X 0.000179123579 = x at hX ⊢
  unfold residual
  generalize hS : S = scale at hScale ⊢
  norm_num at hScale hSqrt hDamp hX
  simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
  normalize_association
  check_eos_interval

private theorem vhigh_endpoint_0 : residual pHigh 0.000179927199 (X 0.000179927199) ≤ 0 := by
  have hScale := scale_bounds
  have hSqrt := sqrt_bounds
  have hDamp := vhigh_damp_0
  have hX := (vhigh_site (r := 0.000179927199) (by norm_num [Set.mem_Icc])).2
  generalize h : X 0.000179927199 = x at hX ⊢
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

private theorem vlow_branch : Coexistence.Branch P pLow pLow vaporLower 0.000179123579 := by
  refine make_branch (by norm_num) (by norm_num) ?_ (by norm_num) ?_ vlow_endpoint_0 vlow_endpoint_1
  · intro r hr
    check_eos_interval
  · intro r hr
    exact vwide_slope ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

private theorem vhigh_branch : Coexistence.Branch P pHigh pHigh 0.000179927199 vaporUpper := by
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

local macro "check_alpha_enclosure" " using " hd:term ", " hl:term : tactic => do
  let precision := Lean.mkIdent `prec
  `(tactic| (
    refine alpha_mem_of_enclosures $hd $hl ?_
    intro damp hDamp contactLog hContactLog
    have hSqrt := sqrt_bounds
    simp only [alphaWithDampingAndLog, JZG.polynomialCoefficients]
    generalize h : Real.sqrt T = sqrtT at hSqrt ⊢
    clear h
    norm_num at hSqrt hDamp hContactLog
    simp only [← Set.mem_Icc] at hSqrt hDamp hContactLog
    norm_num [JZG.dampedCoefficients,
      JZG.polynomialEnergy, JZG.dampedEnergy, JZG.gaussianMoment]
    all_goals simp only [div_eq_mul_inv]
    all_goals norm_num
    all_goals dyadic_interval +kernel [$precision:ident := 64]))

private theorem vlow_gibbs {r : ℝ} (hr : r ∈ Set.Icc vaporLower 0.000179123579) :
    G pLow r ∈ Set.Icc (-7.688841342) (-7.688800133) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < vaporLower).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-8.627435172712) (-8.627434600855) := by
    have hArg : 128 * r ∈ Set.Icc (128 * vaporLower) (128 * 0.000179123579) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (128 * r) ∈ Set.Icc (-3.775404906793) (-3.775404338935) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log2_bounds.2],
      by linarith only [hScaled.2, log2_bounds.1]⟩
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.0001756810493 1.0001756911487 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.0001756596191 0.0001756817169 := by
    check_log_interval from hContact
  have hDamp := vlow_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-0.0018923377) (-0.0018523186) := by
    check_alpha_enclosure using hDamp, hLogContact
  have hX := (vlow_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-0.028818870380) (-0.028818846746) := by
    check_log_interval from hX
  have hPV : pLow / (T * r) ∈ Set.Icc 0.969716363607 0.969716914390 := by
    have hDen : 0 < T * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold Coexistence.potential AssociatingSoftSAFT.helmholtz AssociatingSoftSAFT.alpha
    Association.alpha Association.alphaFromSiteFraction
  exact ⟨by linarith only [hLog.1, hAlpha.1, hLogX.1, hX.2, hPV.1],
    by linarith only [hLog.2, hAlpha.2, hLogX.2, hX.1, hPV.2]⟩

private theorem vhigh_gibbs {r : ℝ} (hr : r ∈ Set.Icc 0.000179927199 vaporUpper) :
    G pHigh r ∈ Set.Icc (-7.684629116) (-7.684587912) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 0.000179927199).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-8.622958242887) (-8.622957673548) := by
    have hArg : 128 * r ∈ Set.Icc (128 * 0.000179927199) (128 * vaporUpper) :=
      ⟨mul_le_mul_of_nonneg_left hr.1 (by norm_num), mul_le_mul_of_nonneg_left hr.2 (by norm_num)⟩
    have hScaled : Real.log (128 * r) ∈ Set.Icc (-3.770927976967) (-3.770927411628) := by
      check_log_interval from hArg
    rw [log_scale hPos]
    exact ⟨by linarith only [hScaled.1, log2_bounds.2],
      by linarith only [hScaled.2, log2_bounds.1]⟩
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.0001764686527 1.0001764787522 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.0001764470839 0.0001764691817 := by
    check_log_interval from hContact
  have hDamp := vhigh_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-0.0019007366) (-0.0018607175) := by
    check_alpha_enclosure using hDamp, hLogContact
  have hX := (vhigh_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-0.028942807875) (-0.028942784246) := by
    check_log_interval from hX
  have hPV : pHigh / (T * r) ∈ Set.Icc 0.969587524186 0.969588072454 := by
    have hDen : 0 < T * r := mul_pos (by norm_num) hPos
    exact ⟨(le_div_iff₀ hDen).mpr (by linarith only [hr.2]),
      (div_le_iff₀ hDen).mpr (by linarith only [hr.1])⟩
  unfold Coexistence.potential AssociatingSoftSAFT.helmholtz AssociatingSoftSAFT.alpha
    Association.alpha Association.alphaFromSiteFraction
  exact ⟨by linarith only [hLog.1, hAlpha.1, hLogX.1, hX.2, hPV.1],
    by linarith only [hLog.2, hAlpha.2, hLogX.2, hX.1, hPV.2]⟩

private theorem lwide_gibbs {r p : ℝ} (hr : r ∈ Set.Icc liquidLower liquidUpper)
    (hp : p ∈ Set.Icc pLow pHigh) :
    G p r ∈ Set.Icc (-7.687229335) (-7.686317886) := by
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < liquidLower).trans_le hr.1
  have hLog : Real.log r ∈ Set.Icc (-0.718922580412) (-0.718922470619) := by
    check_log_interval from hr
  have hContact : Chain.contact T (M * r) ∈ Set.Icc 1.8973034818940 1.8973058706804 := by
    check_eos_interval
  have hLogContact : Real.log (Chain.contact T (M * r)) ∈ Set.Icc 0.6404336520699 0.6404349231121 := by
    check_log_interval from hContact
  have hDamp := lwide_damping hr
  have hAlpha : SoftSAFT.alpha T M r ∈ Set.Icc (-2.4584540806) (-2.4575455499) := by
    check_alpha_enclosure using hDamp, hLogContact
  have hX := (lwide_site hr).2
  have hLogX : Real.log (X r) ∈ Set.Icc (-2.722240898971) (-2.722240294608) := by
    check_log_interval from hX
  have hPV : p / (T * r) ∈ Set.Icc 0.000356466818 0.000358022744 := by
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
    (coupling_nonneg ⟨hPos.le, hr.2.trans hHi⟩)

/-- One coexistence pressure at 310.5 K for the stated vapor and liquid windows. -/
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
  pressure := 0.00023018543219920247
  vaporDensity := 0.00017951365423311282
  liquidDensity := 0.48727700125586532
  pressureTolerance := 0.00000052
  vaporDensityTolerance := 0.00000042
  liquidDensityTolerance := 0.000000026

theorem juliaProposal_checked : checkProposal juliaProposal = true := by
  decide +kernel

/-- The recorded Julia proposal meets the exact two-branch coexistence specification. -/
theorem juliaProposal_satisfies_coexistence : ProposalSpec juliaProposal :=
  checkProposal_sound juliaProposal_checked

namespace LiquidTestbed

/-!
# Direct and inverse liquid-state checks at 310.5 K

The direct state uses exact reduced molecular density 0.49. The inverse
state uses exact reduced pressure 0.083 on the same ascending branch.
The Julia density estimate is interpreted as the exact decimal shown.
-/

local notation "testDensity" => (0.49 : ℝ)
local notation "inverseLo" => (0.48999 : ℝ)
local notation "inversePressure" => (0.083 : ℝ)
local notation "juliaDensity" => (0.48999310471386198 : ℝ)

/-- Compressibility factor of the encoded ethanol EOS. -/
noncomputable def compressibilityFactor (r : ℝ) : ℝ := P r / (T * r)

/-- Reduced isothermal compressibility, scaled by the pressure unit ε/σ³. -/
noncomputable def reducedCompressibility (r : ℝ) : ℝ := 1 / (r * deriv P r)

private theorem liquid_contact {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    0 < g r := by
  check_eos_interval

private theorem liquid_coupling {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    0 ≤ K r :=
  coupling_nonneg ⟨(by norm_num : (0 : ℝ) ≤ inverseLo).trans hr.1,
    hr.2.trans (by norm_num)⟩

local macro "check_liquid_coupling" : tactic => do
  let precision := Lean.mkIdent `prec
  `(tactic| (
    have hScale := scale_bounds
    generalize hS : S = scale at hScale ⊢
    clear hS
    norm_num at hScale
    simp only [← Set.mem_Icc] at hScale
    normalize_association
    all_goals dyadic_interval +kernel [$precision:ident := 96]))

private theorem lower_site :
    D inverseLo ∈ Set.Icc 29.74287751665962801 29.74287751744025723 ∧
    X inverseLo ∈ Set.Icc 0.06505571896662405 0.06505571896827997 := by
  have hK : K inverseLo ∈ Set.Icc 220.90969074275423 220.90969075436325 := by
    check_liquid_coupling
  have hD := rad_mem hK (dl := 29.74287751665962801) (dh := 29.74287751744025723)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem direct_site :
    D testDensity ∈ Set.Icc 29.74404323016928041 29.74404323094991938 ∧
    X testDensity ∈ Set.Icc 0.06505325226665520 0.06505325226831101 := by
  have hK : K testDensity ∈ Set.Icc 220.92702691954478 220.92702693115440 := by
    check_liquid_coupling
  have hD := rad_mem hK (dl := 29.74404323016928041) (dh := 29.74404323094991938)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem proposal_site :
    D juliaDensity ∈ Set.Icc 29.74323943117452969 29.74323943195516152 ∧
    X juliaDensity ∈ Set.Icc 0.06505495311990762 0.06505495312156350 := by
  have hK : K juliaDensity ∈ Set.Icc 220.91507296504387 220.91507297665307 := by
    check_liquid_coupling
  have hD := rad_mem hK (dl := 29.74323943117452969) (dh := 29.74323943195516152)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem window_site {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    D r ∈ Set.Icc 29.74161693871408264 29.74530373179537058 ∧
    X r ∈ Set.Icc 0.06505058520308683 0.06505838661600737 := by
  have hK : K r ∈ Set.Icc 220.89094453230114 220.94577352418987 := by
    check_liquid_coupling
  have hD := rad_mem hK (dl := 29.74161693871408264) (dh := 29.74530373179537058)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hD, fraction_mem hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem lower_damping :
    Real.exp (-(3 * (M * inverseLo) ^ 2)) ∈ Set.Icc 0.11296341548407241 0.11296341548411242 := by
  check_damping

private theorem direct_damping :
    Real.exp (-(3 * (M * testDensity) ^ 2)) ∈ Set.Icc 0.11295336099787948 0.11295336099791949 := by
  check_damping

private theorem proposal_damping :
    Real.exp (-(3 * (M * juliaDensity) ^ 2)) ∈ Set.Icc 0.11296029377997494 0.11296029378001495 := by
  check_damping

private theorem window_damping {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    Real.exp (-(3 * (M * r) ^ 2)) ∈ Set.Icc 0.11295336099787948 0.11296341548411242 :=
  damping_mem_on (by norm_num) (by norm_num) hr lower_damping direct_damping

local macro "check_liquid_residual" " using " r:term ", " hd:term ", " hx:term : tactic =>
  `(tactic| (
    have hScale := scale_bounds
    have hSqrt := sqrt_bounds
    have hDamp := $hd
    have hX := $hx
    generalize h : X $r = x at hX ⊢
    unfold residual
    generalize hS : S = scale at hScale ⊢
    clear h hS
    norm_num at hScale hSqrt hDamp hX
    simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX
    normalize_association
    check_eos_interval))

private theorem pressure_mem_of_residual {r lo hi : ℝ} (hg : 0 < g r)
    (hLo : 0 ≤ residual lo r (X r)) (hHi : residual hi r (X r) ≤ 0) :
    P r ∈ Set.Icc lo hi := by
  rw [residual_eq _ _ hg] at hLo hHi
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left hLo hg),
    sub_nonpos.mp (nonpos_of_mul_nonpos_left hHi hg)⟩

/-- Direct pressure evaluation at the specified reduced molecular density. -/
theorem direct_pressure : P testDensity ∈ Set.Icc 0.0832150855 0.0832150875 := by
  apply pressure_mem_of_residual (liquid_contact (by norm_num [Set.mem_Icc]))
  · check_liquid_residual using testDensity, direct_damping, direct_site.2
  · check_liquid_residual using testDensity, direct_damping, direct_site.2

private theorem slope_mem_of_cleared {r lo hi : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity)
    (hLo : lo * (D r * (g r) ^ 2) ≤ slope r (X r) (D r))
    (hHi : slope r (X r) (D r) ≤ hi * (D r * (g r) ^ 2)) :
    deriv P r ∈ Set.Icc lo hi := by
  have hg := liquid_contact hr
  have hk := liquid_coupling hr
  have hFactor : 0 < D r * (g r) ^ 2 :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos hg 2)
  rw [slope_eq hg hk] at hLo hHi
  exact ⟨le_of_mul_le_mul_right hLo hFactor, le_of_mul_le_mul_right hHi hFactor⟩

local macro "check_liquid_slope" " using " r:term ", " damping:term ", " site:term : tactic =>
  `(tactic| (
    have hScale := scale_bounds
    have hSqrt := sqrt_bounds
    have hDamp := $damping
    obtain ⟨hD, hX⟩ := $site
    generalize hx : X $r = x at hX ⊢
    generalize hd : D $r = rad at hD ⊢
    change JZG.damping Real.exp (M * $r) ∈ _ at hDamp
    unfold slope bracketSlope
    generalize hDamping : JZG.damping Real.exp (M * $r) = damp at hDamp ⊢
    generalize hS : S = scale at hScale ⊢
    clear hx hd hDamping hS
    norm_num at hScale hSqrt hDamp hX hD
    simp only [← Set.mem_Icc] at hScale hSqrt hDamp hX hD
    normalize_association
    check_eos_interval))

/-- Direct pressure slope at the specified density. -/
theorem direct_slope : deriv P testDensity ∈ Set.Icc 31.1951 31.1952 := by
  apply slope_mem_of_cleared (by norm_num [Set.mem_Icc])
  · check_liquid_slope using testDensity, direct_damping, direct_site
  · check_liquid_slope using testDensity, direct_damping, direct_site

/-- Both direct response values follow from the checked pressure and slope. -/
theorem direct_response :
    compressibilityFactor testDensity ∈ Set.Icc 0.128422899 0.128422904 ∧
      reducedCompressibility testDensity ∈ Set.Icc 0.0654208 0.0654211 := by
  have hT : 0 < T * testDensity := by norm_num
  have hSlope := direct_slope
  have hDen : 0 < testDensity * deriv P testDensity :=
    mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 31.1951).trans_le hSlope.1)
  refine ⟨⟨(le_div_iff₀ hT).mpr ?_, (div_le_iff₀ hT).mpr ?_⟩,
    ⟨(le_div_iff₀ hDen).mpr ?_, (div_le_iff₀ hDen).mpr ?_⟩⟩
  · linarith only [direct_pressure.1]
  · linarith only [direct_pressure.2]
  · linarith only [hSlope.2]
  · linarith only [hSlope.1]

/-- Uniform pressure-slope floor and ceiling on the inverse density window. -/
theorem inverse_slope {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    deriv P r ∈ Set.Icc 29 34 := by
  apply slope_mem_of_cleared hr
  · check_liquid_slope using r, window_damping hr, window_site hr
  · check_liquid_slope using r, window_damping hr, window_site hr

private theorem inverse_hasDerivAt {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity) :
    HasDerivAt P (deriv P r) r :=
  (pressure_deriv (liquid_contact hr) (liquid_coupling hr)).differentiableAt.hasDerivAt

private theorem inverse_branch : Coexistence.Branch P inversePressure inversePressure
    inverseLo testDensity := by
  have hCont : ContinuousOn P (Set.Icc inverseLo testDensity) :=
    fun _ hr => (inverse_hasDerivAt hr).continuousAt.continuousWithinAt
  refine ⟨by norm_num, by norm_num, hCont, ?_, ?_, ?_⟩
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont fun _ hr =>
      (by norm_num : (0 : ℝ) < 29).trans_le (inverse_slope (interior_subset hr)).1
  · have hg : 0 < g inverseLo := liquid_contact (by norm_num [Set.mem_Icc])
    have h : residual inversePressure inverseLo (X inverseLo) ≤ 0 := by
      check_liquid_residual using inverseLo, lower_damping, lower_site.2
    rw [residual_eq _ _ hg] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h hg)
  · exact (by norm_num : inversePressure ≤ (0.0832150855 : ℝ)).trans direct_pressure.1

/-- Exactly one density in the liquid window solves the specified pressure. -/
theorem inverse_unique :
    ∃! r, r ∈ Set.Icc inverseLo testDensity ∧ P r = inversePressure := by
  obtain ⟨r, hr, hP⟩ := inverse_branch.exists_root inversePressure ⟨le_rfl, le_rfl⟩
  exact ⟨r, ⟨hr, hP⟩, fun y hy => inverse_branch.strictMonoOn.injOn hy.1 hr (hy.2.trans hP.symm)⟩

/-- Pressure residual of the recorded Julia estimate as an exact decimal. -/
theorem proposal_residual : |P juliaDensity - inversePressure| ≤ 0.000000001 := by
  have h : P juliaDensity ∈ Set.Icc 0.082999999 0.083000001 := by
    apply pressure_mem_of_residual (liquid_contact (by norm_num [Set.mem_Icc]))
    · check_liquid_residual using juliaDensity, proposal_damping, proposal_site.2
    · check_liquid_residual using juliaDensity, proposal_damping, proposal_site.2
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The checked residual and uniform slope floor bound the density error. -/
theorem inverse_density_error {r : ℝ} (hr : r ∈ Set.Icc inverseLo testDensity)
    (hP : P r = inversePressure) : |juliaDensity - r| ≤ 0.00000000004 := by
  have he : juliaDensity ∈ Set.Icc inverseLo testDensity := by norm_num [Set.mem_Icc]
  have growth {a b : ℝ} (ha : a ∈ Set.Icc inverseLo testDensity)
      (hb : b ∈ Set.Icc inverseLo testDensity) (hab : a ≤ b) :
      29 * (b - a) ≤ P b - P a :=
    (convex_Icc (𝕜 := ℝ) inverseLo testDensity).mul_sub_le_image_sub_of_le_deriv
      inverse_branch.continuous
      (fun _ hz => (inverse_hasDerivAt (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun _ hz => (inverse_slope (interior_subset hz)).1) a ha b hb hab
  have hBound := abs_le.mp proposal_residual
  rcases le_total r juliaDensity with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hGrowth := growth hr he h
    rw [hP] at hGrowth
    linarith only [hGrowth, hBound.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hGrowth := growth he hr h
    rw [hP] at hGrowth
    linarith only [hGrowth, hBound.1]

end LiquidTestbed

end LeanSAFT.EthanolSaturation
