module

public import LeanSAFT.Pure.PCSAFT
import Mathlib.Tactic.Linarith

/-!
# Original SAFT for pure fluids, Cotterman segment option

Chapman et al. (1989), doi:10.1016/0378-3812(89)80308-5, Eqs. 1–8 and 13.
Chapman et al. (1990), doi:10.1021/ie00104a021, Eqs. 1–3, 11–20 and 28–36.
The 1990 Table I fits used the alternative Twu segment equation.

Inputs are m, σ in Å, ε/k and εAB/k in K, dimensionless κ, T in K and
molar density c in mol/m³. One donor and one acceptor can cross-bond.
For a nonassociating fluid set εAB = κ = 0.
-/

@[expose] public section

namespace LeanSAFT.Pure.Original
open ScalarLike

/-- The installed Clapeyron 0.6.26 ogSAFT omits the second term of Eq. 3. -/
inductive DiameterRule where
  | chapman1990
  | clapeyron
  deriving DecidableEq

variable {α : Type} [RationalLike α]

def correction : DiameterRule → α
  | .chapman1990 => 0.025337
  | .clapeyron => 0

def diameter (rule : DiameterRule) (m σ ε T : α) :=
  let t := T / ε
  let f := 0.0010477 + correction rule * (m - 1) / m
  σ * ((1 + 0.2977*t) / (1 + 0.33163*t + f*t^2))

/-- Segment dispersion divided by RT, with r = ρ_R and u = 1/T_R. -/
def dispersion (r u : α) :=
  let a := r * (-8.5959 + r * (-4.5424 + r * (-2.1268 + r * 10.285)))
  let b := r * (-1.9075 + r * (9.9724 + r * (-22.216 + r * 15.904)))
  u * (a + u * b)

/-- Dimensionless residual Helmholtz energy per molecule. -/
def alpha {K : Type} [ScalarLike K] (rule : DiameterRule) (m σ ε εAB κ T c : K) :=
  let d := diameter rule m σ ε T
  let ρ := c * numberScale
  let η := PC.packing pi m ρ d
  let r := 6 / sqrt 2 / pi * η
  let g := PC.contact η
  let k := ρ * d^3 * g * κ * (exp (εAB / T) - 1)
  PC.spheres m η + m * dispersion r (ε / T) + (1 - m) * log g + association k

theorem diameter_bounds (rule : DiameterRule) {m σ ε T : ℝ}
    (hm : 1 ≤ m) (hs : 0 < σ) (he : 0 < ε) (ht : 0 < T) :
    0 < diameter rule m σ ε T ∧ diameter rule m σ ε T < σ := by
  have hc : 0 ≤ (correction rule : ℝ) := by cases rule <;> norm_num [correction]
  have h1 : 0 < m := by linarith
  have h2 : 0 ≤ m - 1 := sub_nonneg.mpr hm
  have h3 : 0 < T / ε := div_pos ht he
  have h4 : 0 ≤ (0.0010477 + correction rule * (m - 1) / m) * (T / ε)^2 := by
    positivity
  unfold diameter
  dsimp only
  refine ⟨by positivity, mul_lt_of_lt_one_right hs ((div_lt_one (by positivity)).2 ?_)⟩
  linarith only [h3,h4]

end LeanSAFT.Pure.Original
