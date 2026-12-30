# Why the SAFT-VR Mie chain becomes very negative

The extra pressure roots in [the Gibbs comparison](STABILITY.md) occur
where the **reference contact value is tiny**. The chain formula divides a
positive perturbation correction by that value. Much closer to the
singularity at η = 1 the reference contact grows again. The chain then
diverges for a different reason.

[Alsaifi et al. (2019)](https://doi.org/10.1021/acs.iecr.8b04656)
already reported unphysical behavior for nonspherical SAFT-VR Mie
fluids using bifurcation analysis. See also the [author's overview](https://faculty.kfupm.edu.sa/che/alsaifi/page3.html).
The comparison here uses their abstract and overview. We do not
claim priority for the phenomenon or for the mechanism. The purpose is to
give checkable bounds and a proof for a specified model and domain.

## Where the number comes from

[Lafitte et al. (2013)](https://doi.org/10.1063/1.4819786), Table III,
gives the pure parameters. In order $(m,\sigma,\epsilon/k_B,\lambda_r,\lambda_a)$
they are (1.8514, 4.0887 Å, 273.64 K, 13.65, 6) and
(1.9600, 3.4914 Å, 168.15 K, 7.6134, 6). Ethanol has two association sites.
The chain calculation itself uses no site parameters.

Write $x=\sigma/d$, $u=\epsilon/(k_BT)$, $s=1-\eta$, and let $g_0$ denote
the hard-sphere radial distribution at **σ**, with hard-sphere diameter **d**.
At the recorded diameters $x$ is 1.02859 and 1.05619, within the distance
range $1<x<\sqrt{2}$ given for Eq. 46. This distance condition says nothing
about physical validity at extreme packing.

Combining Eqs. 43, 45–50, 64–66 and 71–72 gives the dimensionless
Helmholtz chain contribution per molecule used in
[VRMie.lean](../../LeanSAFT/Pure/VRMie.lean).

$$
L=\ln g_0,\quad N=u g_1+u^2(1+\gamma)g_2^{\rm MCA},\qquad
a_{\rm chain}=(1-m)(L+N e^{-L}).
$$

[Contact.lean](Contact.lean) proves the following inequalities for **every**
density in each closed interval and every diameter within $10^{-6}$ Å
of the recorded diameter. This covers the additional local minima whose
existence was proved separately, without having to represent their exact
densities.

| Fluid | T (K) | Density (mol/m³) | Lean bound |
|---|---:|---:|---:|
| n-Butane | 320 | 25,300–25,424 | $L<-60$ |
| Ethanol | 310.5 | 38,000–38,800 | $L<-10$ |

At the **numerical** extra roots for the recorded diameters, the
[term decomposition](mechanism.csv) gives the following values.

| Fluid | η | $g_0$ | $u g_1$ | $u^2 g_2$ | $(1-m)L$ | $(1-m)N/g_0$ |
|---|---:|---:|---:|---:|---:|---:|
| n-Butane | 0.931285 | 7.692 × 10⁻³¹ | 15.43968 | −0.00398 | +59.04 | −1.70848 × 10³¹ |
| Ethanol | 0.861717 | 1.099 × 10⁻⁶ | 6.58237 | −0.00404 | +13.17 | −5.74526 × 10⁶ |

The very large negative value comes from the correction. The base
contribution is positive at both points. The signs and magnitudes of
the individual perturbation terms in this table are numerical results.
The bounds on $L$ and the lower-potential counterexamples are Lean results.

![Two curves for log contact at the extra roots and scaled log contact near unit packing](contact.png)

The solid markers use the recorded-diameter numerical roots. The open
markers show the limiting coefficients multiplied by 1,000. The panels
have different vertical scales and cover different density ranges.

## What happens as η approaches one

[Chain.lean](Chain.lean) proves the following steps over the reals.

1. Collect Eqs. 46–50 over a common denominator. For the polynomial
   $P$ defined by `poly`, $L=-\ln s+P(1-s,x)/s^3$. Evaluating its
   numerator at one and factoring gives
   $P(1,x)=5(x-1)^2(x+2)/6=:B(x)>0$ for $x>1$.
2. Since $s^3\ln s\to0$, we have $s^3L\to B(x)$. Thus $g_0$ eventually
   grows without bound. Extrapolating the small denominator at the
   finite roots all the way to unit packing would give the wrong limit.
3. For each exponent $a,r,2a,a+r,2r$, the effective packing polynomial
   at one must differ from one and the exponent must exceed four.
   Lean checks both conditions for both parameter sets. The moment
   terms and their derivatives have poles of at most fourth order.
   The hard-sphere compressibility factor, its derivative and the
   empirical multiplier remain finite. Consequently $s^4N$ extends
   continuously to zero.
4. The scaled correction $s^3 N e^{-L}=s^4N\exp(-P/s^3)$ tends to zero.
   For fixed $x>1$ and $m>1$ the chain therefore satisfies

$$
\lim_{\eta\uparrow1}(1-\eta)^3 a_{\rm chain}=(1-m)B(x)<0,
\qquad a_{\rm chain}\longrightarrow-\infty.
$$

The theorem `decomposition` checks the link to `Mie.atDiameter`, including
the identity $\bar\eta=\eta x^3$. The limit theorems hold for every fixed
$x>1$ at these exponents, including each diameter in the two bands.
They do not assert a uniform rate. For $m=1$ the chain vanishes.

**Scope.** This is a chain limit. Even the first dispersion term can
have a cubic pole. For orientation, using the moments of Eqs. 28–29
and the correction in Eq. 33 gives $b_\lambda=x^\lambda(I_\lambda/2-9J_\lambda)$
and coefficient $12muC(b_a-b_r)$ for first-order dispersion, where $C$
is the Mie prefactor. The numerical coefficients are −0.10165 and
−0.16163. The corresponding chain coefficients are −0.001757 and
−0.007718. The [full potential proof](UNBOUNDED.md) treats every term
and bounds the sum of the two cubic coefficients over both diameter bands.
The [finite stability proof](STABILITY.md) already refutes unrestricted
minimality. Neither calculation establishes a physical high-density phase
or an optimal cutoff.

## Independent numerical checks

[mechanism.py](mechanism.py) evaluates the expanded contact polynomial,
integrates the radial moments directly and differentiates the perturbation
expressions at 70 decimal digits using mpmath. For example, with $A,R$
the attractive and repulsive moments it differentiates
$\eta(A-R)$ instead of using the coded analytic derivatives. The six
points per fluid are vapor, liquid, the upper end of the certified scan,
a dense trial, the extra numerical root, and the upper end of its interval.
[Input densities and diameters](reference/chain_points.csv) are checked
against the recorded rows of [stability.csv](stability.csv) and explicit
trial and endpoint values.

| Comparison over 12 states | Largest absolute difference divided by max(1, abs(reference)) |
|---|---:|
| [Julia engine](reference/chain_engine.csv) chain vs independent calculation | 4.57 × 10⁻¹³ or less |
| [Clapeyron.jl](reference/chain_clapeyron.csv) chain at matched d vs independent calculation | 3.50 × 10⁻¹¹ or less |
| [FeOS](reference/chain_feos.csv) combined dispersion and chain vs Julia sum | 2.22 × 10⁻¹¹ or less |

Julia uses 256-bit arithmetic with some binary64 inputs. The current
`saftvrmie.jl` SHA-256 begins `b2f62da9`. The [earlier freeze](reference/julia.json)
used `6ae1ff21`. The parameter file is unchanged. The new
[engine probe](reference/chain_engine.jl) pins the current hash and the
replay checks that all three recorded terms at the two extra roots agree
with the earlier results to a scaled tolerance of $10^{-15}$. The old
benchmark and its hash checks are unchanged.

[Clapeyron](reference/chain_clapeyron.jl) also reports its default
diameter and chain. FeOS uses its own diameter and exposes only the
combined contribution. These are **fixed-density energy comparisons**.
The pressure in the FeOS CSV is diagnostic. In particular, feeding the
rounded extra roots to FeOS gives about −1.37 × 10³² Pa and −6.77 × 10⁵ Pa.
Those are far from coexistence. Pressure is extremely sensitive to the
density, diameter and rounding there. No independent pressure-root solve
in FeOS or Clapeyron is claimed.

## Reproduce from the repository root

The numerical replay needs Python and mpmath 1.3.0. The optional plot
uses NumPy and Matplotlib. The analytic proof uses the standard Lean
axioms. The two concrete interval checks also trust `native_decide`.
The modules print their dependencies during the build.

```sh
lake build Verification.Mie.Chain Verification.Mie.Contact
python Verification/Mie/stability.py
python Verification/Mie/mechanism.py
python Verification/Mie/plot_contact.py
```

To rerun the external comparisons with Julia 1.12.6, the specified engine
source, Clapeyron.jl 0.6.26 and FeOS 0.10.1 with si_units, use a fresh
output directory. Set `ENGINE` to the IsmailThermoEngine project directory.

```sh
ref=Verification/Mie/reference
out=.lake/mie-comparison
mkdir -p "$out"
julia --startup-file=no --threads=1 --compiled-modules=existing --project="$ENGINE" "$ref/chain_engine.jl" "$ref/chain_points.csv" "$out/chain_engine.csv"
julia --startup-file=no --threads=1 --compiled-modules=existing --project="@v1.12" "$ref/chain_clapeyron.jl" "$ref/chain_points.csv" "$out/chain_clapeyron.csv"
python Verification/Mie/mechanism.py --inputs "$out" --db "$ENGINE/refs/feos/parameters/saftvrmie/lafitte2013.json" --output "$out/mechanism.csv"
```
