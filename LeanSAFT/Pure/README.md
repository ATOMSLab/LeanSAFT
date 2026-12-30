# Pure-fluid SAFT

This first model layer takes temperature in K and molar density in mol/m³.
It evaluates the residual Helmholtz energy per molecule divided by kT
and the **total pressure in Pa**, including the ideal contribution.
The scope is one nonpolar species, either nonassociating or with one
donor and one acceptor. The four models share the regular two-site root
in [Common.lean](Common.lean). No mixture or phase solver is involved.

## Run a calculation

From the repository root use `lake build` for the theory and `lake test`
for the numerical regression checks. To try a state, save the following in
`Example.lean` and run `lake env lean Example.lean`.

```lean
import LeanSAFT.Pure.OriginalSAFT
import LeanSAFT.Pure.SoftSAFT
import LeanSAFT.Pure.VRMie
import Execution.Density

open LeanSAFT.Pure LeanSAFT.Execution

-- Propane at 300 K, 1000 mol/m³. Pressure is about 1.054197 MPa.
#eval Soft.pressure 2.002 4.019 246.03 0 0 300 (1000 : Float)

-- Ethanol at 310.5 K, 5 mol/m³. Seed the molar density derivative with 1.
#eval (Original.alpha .chapman1990 1.522 3.668 263.72 2616.52 0.012 310.5
  (⟨5, 1⟩ : Tangent)).pressure 310.5 5
#eval (PC.alpha 2.3827 3.1771 198.24 2653.4 0.032384 310.5
  (⟨5, 1⟩ : Tangent)).pressure 310.5 5
#eval (Mie.alpha 1.96 3.4914 168.15 7.6134 6 2833.7 0.34558 310.5
  (⟨5, 1⟩ : Tangent)).pressure 310.5 5
```

For original SAFT select `.chapman1990` or `.clapeyron` first.
The numerical inputs start with segment count m, size σ in Å and ε/k in K.
For Mie, the repulsive and attractive exponents follow. The last four
arguments are the association energy divided by k in K, the model's
bonding parameter, temperature and molar density. Set both association
arguments to zero for a nonassociating fluid.

| Model | Bonding parameter | Equations and proof entry points |
| --- | --- | --- |
| [Original SAFT](OriginalSAFT.lean) | Dimensionless κ multiplying d³ | `diameter_bounds` proves 0 < d < σ for both conventions. The [coexistence checks](../../Verification/Original/) cover n-butane and ethanol with Cotterman dispersion. |
| [soft-SAFT](SoftSAFT.lean) | Volume in Å³, with 4π applied inside the equation | [SoftTheory](SoftTheory.lean) differentiates the JZG monomer, chain contact and association term. `pressure_fromHelmholtz` identifies the analytic pressure with the TH-02 working expression at positive contact and nonnegative coupling. |
| [PC-SAFT](PCSAFT.lean) | Dimensionless κ multiplying σ³ | [PCTheory](PCTheory.lean) bounds the diameter and packing fraction, proves regularity of hard chain and dispersion, and applies TH-02 to the two-site residual in `pressure_2B`. The sufficient packing cap uses σ instead of d(T). |
| [SAFT-VR Mie](VRMie.lean) | Bonding radius divided by σ | [MieTheory](MieTheory.lean) checks the prefactor, the 12–6 limit, propagation of a supplied diameter enclosure to packing fraction and the derivative of the hard-sphere factor in the chain term. |

Use positive temperatures, sizes, energies and densities. For the PC
domain result take m ≥ 1. For the Mie implementation take lr > la > 4,
positive diameter, physically valid bonding geometry, packing fraction
below one and nonsingular correlation denominators. The diameter follows
the FeOS convention in the Julia engine, using up to four Halley updates
and a ten-point Gauss–Legendre rule. `Mie.atDiameter` also accepts an
external diameter. The packing theorem accepts any proven diameter enclosure.
The [separate pressure check](../../Verification/Mie/) differentiates
`Mie.atDiameter` in density and bounds total pressure sensitivity to
diameter. It propagates the Barker–Henderson error at ten pure-fluid
states, including two with ethanol association. Run `lake build Verification`
to check these numerical certificates.

## Numerical evidence

[Execution/Pure.lean](../../Execution/Pure.lean) evaluates all four
residuals over a [first-order dual number](../../Execution/Density.lean)
and uses the density derivative in the TH-02 pressure equation.
The same algebraic definitions specialize to real numbers for proofs.
The propane check also reads the repository's generated input directly.
There is no change to the JSON schema.

[Original SAFT](../../Execution/Reference/original.csv) adds eight fixed-density
checks against Clapeyron 0.6.26, four with each diameter convention.
See [the equation audit](../../Verification/Original/) for the four
coexistence certificates, parameter provenance and reproduction commands.

The [comparison table](../../Execution/Reference/pure.csv) records the
32 other fixed states, 5 mol/m³ and a second density for each model and fluid.
Two dense Mie pressures are negative. These are fixed-density tests and
have no implied phase label. The checks use absolute tolerances of
10⁻⁹ for the reduced residual and 0.01 Pa for pressure.

| Model | States | Largest absolute residual difference | Largest absolute pressure difference (Pa) |
| --- | ---: | ---: | ---: |
| soft-SAFT | 8 | 4.83 × 10⁻¹³ | 1.82 × 10⁻⁵ |
| PC-SAFT | 14 | 4.00 × 10⁻¹⁵ | 2.64 × 10⁻⁷ |
| SAFT-VR Mie | 10 | 5.24 × 10⁻¹⁴ | 5.59 × 10⁻⁶ |

The [optional Julia script](../../Execution/Reference/pure.jl) generated
the first six columns with IsmailThermoEngine (SoftSAFTBackend 0.3.0-dev.4).
With that external project available, run
`julia --startup-file=no --project=/path/to/IsmailThermoEngine Execution/Reference/pure.jl`.
The numerical tests run without Julia. They check agreement with one
implementation and provide no proof of floating-point accuracy or
experimental validity.

## Sources and conventions

- The [API map](../API-map.md) references 12–15 cover the JZG monomer,
  raw chain contact and soft-SAFT convention. The association integral
  and parameter normalization follow the Julia `blas_vega` branch.
- PC-SAFT follows Gross and Sadowski (2001, 2002) with the coefficient
  precision of `pcsaft.jl` and the Gross 2001 and 2002 parameter sets.
- SAFT-VR Mie follows Lafitte et al. (2013). The examples use the
  `lafitte2013.json` parameter set and the bonding-radius convention
  in `saftvrmie.jl`. The model-specific ethanol bonding parameters
  cannot be interchanged.
