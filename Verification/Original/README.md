# Original SAFT for two pure fluids

The question is whether the same isotherm has one vapor–liquid coexistence
triple in two proposed density windows. The primary calculation uses the
1990 diameter and the Cotterman segment option. The comparison changes only
the diameter rule to match the installed Clapeyron.jl 0.6.26 `ogSAFT`.

## What the papers specify

- [Chapman et al. (1989)](https://doi.org/10.1016/0378-3812(89)80308-5),
  Eqs. 1–8 and 13, give the segment, chain and association decomposition,
  site balance, contact value and packing fraction. The results on p. 34
  use a Twu argon segment equation.
- [Chapman et al. (1990)](https://doi.org/10.1021/ie00104a021),
  Eqs. 1–3, 11–20 and 28–36, give the diameter, pure-fluid association,
  chain and one explicit segment option. The text following Eq. 36 and
  the Table I footnote identify the **Twu** option for the fitted examples.
  Table I uses m = 4 for n-butane and has no ethanol entry. The cases here
  use **Cotterman**, so they do not reproduce Fig. 14 or the Table I fits.

[OriginalSAFT.lean](../../LeanSAFT/Pure/OriginalSAFT.lean) uses
$t=T/(ε/k_B)$, $u=1/t$, $n=6.02214076×10^{-7}c$ molecules per Å³
for molar density $c$ in mol/m³. Equations 1–3 give

$$
d=σ\frac{1+0.2977t}{1+0.33163t+f(m)t^2},\qquad
f(m)=0.0010477+0.025337(m-1)/m.
$$

In [ogSAFT.jl](https://github.com/ClapeyronThermo/Clapeyron.jl/blob/v0.6.26/src/models/SAFT/ogSAFT/ogSAFT.jl)
the active `f_d` keeps only 0.0010477. The second term is commented out.
For m = 1 the rules coincide. Both implementations use the pure limit of
the hard-sphere reference, $η=πnmd^3/6$, $g=(1-η/2)/(1-η)^3$ and
$r=6η/(\sqrt{2}π)$. The two polynomials in `dispersion` match the eight
coefficients of Eqs. 35–36 and `a_disp`. Calling them $a_1(r),a_2(r)$
including the leading $r$, the residual per molecule in units of $k_BT$ is

$$
α^r=m\left[\frac{4η-3η^2}{(1-η)^2}+u(a_1+ua_2)\right]
+(1-m)\log g+2\log X-X+1.
$$

For one donor and one acceptor with cross-bonding only,
$K=nd^3gκ[\exp((ε_{AB}/k_B)/T)-1]$ and $X=2/(1+\sqrt{1+4K})$.
The dimensionless $κ$ multiplies **d³**, as in Eq. 18 and the Julia
`Δ` function, despite the Julia docstring labeling the input as m³.
Zero association gives $X=1$. The site-fraction proof is in
[Common.lean](../../LeanSAFT/Pure/Common.lean).

## Fixed inputs

Both runs use the same `ogSAFT_like.csv` and `ogSAFT_assoc.csv` values in
[Clapeyron 0.6.26](https://github.com/ClapeyronThermo/Clapeyron.jl/tree/v0.6.26/database/SAFT/ogSAFT).
The source fields are empty. No parameter refit or experimental comparison
is implied.

| Fluid | T (K) | m | σ (Å) | ε/k (K) | εAB/k (K) | κ |
|---|---:|---:|---:|---:|---:|---:|
| n-butane | 320 | 2.163 | 3.784 | 214 | 0 | 0 |
| ethanol | 310.5 | 1.522 | 3.668 | 263.72 | 2616.52 | 0.012 |

## Certified closed intervals

| Fluid | Diameter | Pressure (Pa) | Vapor (mol/m³) | Liquid (mol/m³) |
|---|---|---:|---:|---:|
| n-butane | Eq. 3 | [489739.22, 489739.23] | [200.90284, 200.90286] | [10008.03294, 10008.03296] |
| ethanol | Eq. 3 | [15373.21, 15373.22] | [6.01638, 6.01640] | [18901.78785, 18901.78788] |
| n-butane | ogSAFT | [461042.50, 461042.52] | [189.13075, 189.13078] | [9421.60317, 9421.60320] |
| ethanol | ogSAFT | [14980.88, 14980.89] | [5.86284, 5.86286] | [18419.40983, 18419.40986] |

At fixed T all density dependence of the residual enters through $cd^3$.
Holding this product fixed leaves $α^r$ and $Z$ unchanged. The ideal
$\log c$ term shifts equally in both phases. So changing d scales both
densities and pressure by the same inverse-cube factor. This explains
the observed increases of 6.2243% and 2.6189% on restoring Eq. 3.
This scaling argument is a separate analytical check.

## Proof and scope

In [Saturation.lean](Saturation.lean), `Spec.checked` has the real
residual in its type. `Spec.read_eq` matches its interval evaluation to
the executable checker. `Spec.along` encloses the pressure and its
density slope by differentiating the residual. `Spec.pressure_eq`
identifies $p=cRT(1+c\,∂_cα^r)$ with TH-02. `Window.certify` uses
centered bounds and the derivative of $\log c+α^r+q/(RTc)$ at imposed
pressure q to enclose Gibbs energies on each branch.

`Box.certified` uses the [branch theorem](../Mie/Branches.lean) to prove
strictly increasing pressure on each window and exactly one triple
$(p,c_v,c_l)$ in the box with both pressures equal to p and equal molar
Gibbs energies. It also proves $0<η<1$ for every positive density through
the liquid upper endpoint. The four theorems in `OriginalCheck.Examples`
use `native_decide` for the rational checks, so the native compiler is
part of the trust boundary. The [global proof](Stability.lean) adds a minimum over **all** positive
trial densities with η < 1, separately for each row. It does not require
exactly three pressure roots. The numerical scans also use `native_decide`.

## Global Gibbs comparison

For each certified triple define $G(c)=\log c+α^r(c)+p/(RTc)$.
At coexistence both phases minimize this fixed-pressure potential
on the entire open domain. It equals reduced molar Gibbs energy at a
pressure root up to a common constant.

| Fluid | Diameter | End of finite cover (mol/m³) | Upper bound on G at coexistence |
|---|---|---:|---:|
| n-butane | Eq. 3 | 27580 | 6.25 |
| n-butane | ogSAFT | 25965 | 6.25 |
| ethanol | Eq. 3 | 40850 | 2.85 |
| ethanol | ogSAFT | 39810 | 2.85 |

1. `Finite.restricted` covers five adjacent density intervals. Pressure
   increases on the first interval and on the one containing the liquid.
   Everywhere else each accepted tile excludes the imposed pressure or
   puts the potential above the listed bound. A compact-minimum argument
   uses $G'(c)=(P(c)-p)/(RTc^2)$ and covers arbitrarily small positive c.
2. `Tail.pole` sets $w=1/(1-η)$. When $η≥6/7$, the sphere term is at
   least $m w^2$. The two dispersion polynomials yield a lower bound of
   $-6m$. The chain and association terms together are at least
   $-30-3w$, using the physical site balance and bounds on logarithms.
   For $w≥7$ and the certified parameters these imply $α^r≥10$.
3. `above` and `combine` show the finite cover reaches this analytic
   region and the remaining terms cannot lower G there. The four
   `OriginalCheck.Examples.*_global` theorems include both the original
   two-branch result and the comparison against every trial density.
   No equality or inequality with experimental data is implied.

## Reproduce from the repository root

```sh
lake build
lake test
lake build Verification.Original.Stability
python Verification/Original/compare.py
julia --startup-file=no --project=@v1.12 --compiled-modules=existing --compile=min -O0 -t1 Execution/Reference/original.jl
```

[compare.py](compare.py) runs Lean on the saved CSV, checks all twelve
decimal values against the compiled interval endpoints and prints the
theorem dependencies. Pass a fresh CSV as the first argument to repeat
the comparison with a new run.

The optional Julia command uses Julia 1.12 with Clapeyron 0.6.26 installed.
[original.jl](../../Execution/Reference/original.jl) runs the stock model
first. The Eq. 3 run uses a fresh instance with a local rescaling of σ
to give the printed d at this T. For the pure model σ cancels in the
dispersion energy ratio. No package files are changed.

[original.csv](../../Execution/Reference/original.csv) records the Julia
proposals and the pressure residuals at the two returned densities. All
12 pressure and density proposals fall inside the boxes. The largest
liquid pressure residual is about 0.048 Pa for ethanol. Lean proves
existence inside the intervals independently of the Julia solver.

[Execution/Pure.lean](../../Execution/Pure.lean) also compares $α^r$ and
total pressure at 5 and 9500 mol/m³ for each row. These are fixed-density
tests, including negative pressures. The largest absolute differences
were 3.56 × 10⁻¹⁵ and 8.20 × 10⁻⁸ Pa, rounded up. These checks test
implementation agreement and give no rigorous floating-point error bound.
