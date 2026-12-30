# Why the packing singularity survives without chain connectivity

[Sign.lean](Sign.lean) extends the [fixed-pressure limit](UNBOUNDED.md)
to an analytic sign test. It also repeats the limit with the chain addend
removed at **unchanged** segment count, packing fraction and diameter.

## What the sign proves

Fix the temperature, diameter and imposed pressure. Let $x=\sigma/d$,
$u=(\epsilon/k_B)/T$, $r=\lambda_r$, $a=\lambda_a$, and let $C$ be the
Mie prefactor. The following conditions suffice for $K<0$.

$$
r>a>4,\qquad m\ge1,\qquad u>0,\qquad 1<x\le10/9 .
$$

Equivalently the diameter test is $0.9\sigma\le d<\sigma$ for positive
diameters. The bound is sufficient. The proof leaves the sign outside
this range open.

Define $s=1-\eta$, with density $c$ following the linear packing relation.
The reduced fixed-pressure potential is
$\Phi_p=\log c+\alpha^{\mathrm{res}}+p/(RTc)$.
Under the regularity assumptions in `both`, the limits are

$$
s^3\Phi_p\to K,\qquad \Phi_p\to-\infty\qquad (s\downarrow0).
$$

The same conclusion holds for $\Phi_p-\alpha_{\mathrm{chain}}$ with its
own strictly negative coefficient. This concerns extrapolated trial
densities. They need not satisfy $P(T,c)=p$. It establishes neither a
second coexistence envelope nor its mechanism. It gives no physical
interpretation to densities approaching unit packing.

## Why the first dispersion term suffices

Using the radial moments of [Lafitte et al. (2013)](https://doi.org/10.1063/1.4819786),
Eqs. 28–34, write

$$
H_\lambda(x)=\int_1^x t^{2-\lambda}\left[\tfrac12-9(t-1)\right]dt,
\qquad b_\lambda=x^\lambda H_\lambda(x).
$$

The term in square brackets changes sign at $19/18$. A pointwise
argument that assumes it stays positive would miss part of the range.
The proof differentiates the closed forms for $H_\lambda$ and uses

$$
\frac{d}{dt}\left[H_r(t)-t^{a-r}H_a(t)\right]
=(r-a)t^{a-r-1}H_a(t).
$$

First compare exponent 2 with $a$. The auxiliary
$H_2(t)=(t-1)(10-9t)/2$ is strictly positive in the interior and
nonnegative at the upper endpoint. The difference starts at zero and
increases strictly, so $H_a(x)>0$ even at $10/9$. Repeat the comparison
with $a,r$ to get $b_r>b_a$. Hence

$$
K=\underbrace{(1-m)\tfrac56(x-1)^2(x+2)}_{\le0}
 +\underbrace{12muC(b_a-b_r)}_{<0}.
$$

For $m=1$ connectivity vanishes identically. For $m>1$ removing the first
summand leaves the strictly negative dispersion coefficient. In both cases
the first-order dispersion term dominates the positive hard-sphere term,
whose divergence is of order $s^{-2}$.

## Which comparison with Alsaifi is being made?

[Alsaifi et al. (2019)](https://doi.org/10.1021/acs.iecr.8b04656),
Table 1, give these nonassociating parameters. Section 5.1 and Figs. 3–4
track volume roots at atmospheric pressure over a temperature sweep.
The imposed pressure is arbitrary in our proof, so it includes 101325 Pa.
The temperatures and sweep endpoints below are our choices.

| Fluid | m | σ (Å) | ε/kB (K) | r | a | Exact BH temperature range certified |
|---|---:|---:|---:|---:|---:|---:|
| Methane | 1 | 3.7412 | 153.360 | 12.650 | 6 | 0 < T ≤ 600 K |
| n-Octane | 2.6253 | 4.4696 | 369.180 | 17.378 | 6 | 0 < T ≤ 1800 K |

We use **Lafitte Eq. 34** as implemented in LeanSAFT. In the supplied
2019 article, Eq. A.10 prints the two B corrections outside the weighted
brackets, with a plus before the second one. The implemented difference
uses the full weighted brackets. We make no assumption about which
grouping the authors used in their software.

`bh_mono` compares the exact BH integrals pointwise and `bh_lt` proves
the strict upper bound by splitting the integral at 1/2. Thus a certified
lower bound at the hot endpoint suffices for the whole real temperature
interval. `methane_range` and `octane_range` prove divergence for both
variants at every such temperature. These are mathematical ranges,
without a claim that the parametrization is accurate throughout.

### Fixed-temperature checks including quadrature uncertainty

The intervals below enclose K across ±0.000001 Å about the recorded
Julia diameter. They cover the exact BH integral, the real GL10 rule at
the recorded cutoff and the binary64 diameter. The continuous sweeps
above use exact BH alone.

| Case | T (K) | Recorded d (Å) | Full K | K without connectivity at unchanged m |
|---|---:|---:|---:|---:|
| Methane | 150 | 3.64502414127252 | (−0.0534, −0.0522) | same |
| n-Octane | 400 | 4.369332984899915 | (−0.1239, −0.1224) | (−0.12182, −0.12023) |
| n-Octane parameters with m set to 1 | 400 | 4.369332984899915 | (−0.0464, −0.0458) | same |

The last row is a synthetic segment control. Its K times 2.6253 gives the
coefficient for n-octane without connectivity. The separate limit theorem
`octane_both` subtracts the chain at the original m. This keeps the mapping
between packing and molar density unchanged. `methane_unbounded` and
`octane_unbounded` additionally check fit denominators and give explicit
unboundedness on the admissible trial set of [Unbounded.lean](Unbounded.lean).

Independent 60-digit numerical integration of the BH and radial integrals
gives the following rounded diagnostics.

| Case | σ/d | Chain | First dispersion | Sum |
|---|---:|---:|---:|---:|
| Methane | 1.02638552 | 0 | −0.05280028 | −0.05280028 |
| n-Octane | 1.02294790 | −0.00215610 | −0.12097402 | −0.12313012 |
| Segment control | 1.02294790 | 0 | −0.04608008 | −0.04608008 |

## Reproduce

From the repository root, with mpmath 1.3.0 for the optional numerical check,

```sh
lake build Verification.Mie.Sign
python Verification/Mie/sign.py
```

The general proofs use standard Lean axioms. The concrete interval checks
also rely on `native_decide`. The module prints axiom dependencies.
Replaying the proof requires no external fluid database or Julia engine.
To regenerate the two recorded cutoff and diameter pairs with the external
IsmailThermoEngine project, set `ENGINE` to its root and run

```sh
julia --startup-file=no --threads=1 --compiled-modules=existing --project="$ENGINE" Verification/Mie/reference/sign_engine.jl
```

The two octane slots in the diameter certificate use the same Julia record.
Lean checks the enclosure at that cutoff. It does not verify the external
Halley iteration or Julia floating-point implementation.
