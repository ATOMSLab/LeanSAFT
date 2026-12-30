# The full fixed-pressure potential has no lower bound

[Unbounded.lean](Unbounded.lean) proves this for n-butane at 320 K and
ethanol at 310.5 K, for every fixed imposed pressure. In particular it
holds at each diameter's own [two-branch saturation pressure](SATURATION.md).

| Fluid | Recorded d (Å, rounded) | Lean enclosure of the leading coefficient K |
|---|---:|---:|
| n-Butane | 3.975040277 | −0.1041 < K < −0.1027 |
| Ethanol (2B) | 3.305670475 | −0.1714 < K < −0.1673 |

Both enclosures cover the full closed band of **±0.000001 Å** around
the recorded binary64 diameter. `Allowed` and `in_band` explicitly cover
the exact Barker–Henderson integral, the real ten-point Gauss–Legendre
rule at the recorded cutoff, and the recorded Julia diameter. The
intervals bound the sign and size of the coefficient. Their widths include
interval overestimation and should not be interpreted as measured
quadrature errors.

## The quantity being minimized

Fix the diameter $d$ and pressure $p$. Use molar density $c$, gap
$s=1-\eta$ and the same potential as [the finite stability proof](STABILITY.md).

$$
\Phi_p(c)=\ln c+\alpha^{\rm res}(d,c)+\frac{p}{RTc},
\qquad
c(s)=\frac{1-s}{\pi m N_A d^3/(6\times10^{30})}.
$$

Here $d$ is in Å and $c$ in mol/m³. Additive temperature-only references
do not affect boundedness. At a pressure root $\Phi_p$ is reduced molar
Gibbs energy up to that reference. At other densities it is the
fixed-pressure variational potential. The theorem concerns **all trial
densities** and does not assert an infinite sequence of pressure roots.

For every allowed $d$ and every fixed $p$, Lean proves

$$
\lim_{s\downarrow0}s^3\Phi_p(c(s))=K(d)<0,\qquad
\lim_{s\downarrow0}\Phi_p(c(s))=-\infty .
$$

The proof also provides a direct unboundedness statement. For any real
threshold there exists a positive trial density with $0<\eta<1$ below
that threshold in potential, even restricting to the trials where all
five effective packing fractions are below one. No uniform convergence
rate over diameters or pressures is asserted.

## Which terms survive?

Let $x=\sigma/d$, $u=(\epsilon/k_B)/T$, $C$ be the Mie prefactor, and
$a=6,r=\lambda_r$. With the radial moments of the
[chain derivation](MECHANISM.md), define
$b_\lambda=x^\lambda(I_\lambda/2-9J_\lambda)$. The theorem uses

$$
K=(1-m)\frac56(x-1)^2(x+2)+12muC(b_a-b_r).
$$

| Term | Limit after multiplication by $s^3$ | Reason |
|---|---:|---|
| Ideal and imposed pressure | 0 | Density approaches a finite positive value. |
| Hard spheres | 0 | The denominator is $s^2$. |
| Chain | $(1-m)5(x-1)^2(x+2)/6$ | [Chain.lean](Chain.lean) proves the scaled perturbation correction vanishes. |
| Dispersion, first order | $12muC(b_a-b_r)$ | Each radial moment has a cubic pole from the packing correction. |
| Dispersion, second order | 0 | The hard-sphere factor vanishes at unit packing and cancels the scaled moment contribution. |
| Dispersion, third order | 0 | The fitted exponential has a finite limit at fixed parameters. |
| Association | 0 | For coupling $k$, Lean bounds this term between $-2-\sqrt{1+4k}$ and 3. The scaled coupling $s^3 k$ has a finite limit, so the scaled radical tends to zero. |

The fit denominators are checked separately. The ethanol bonding volume
is positive throughout the diameter band. The unboundedness witnesses
avoid the packing singularity itself. The two leading terms above are
the only ones needing a joint sign check. At the recorded diameters the
[earlier numerical calculation](mechanism.csv) gives approximately
−0.103404 and −0.169349 for their sums.

## How to review

1. `moment`, `disp`, `spheres` and `assoc` establish the term limits.
2. `residual_limit` uses `Chain.decomposition` to connect them to
   `Mie.atDiameter`. `full` includes the ideal and imposed-pressure terms.
3. `box_mem` proves the coefficient interval sound. `certify` combines
   that enclosure with the diameter result and the limit. `escape` proves
   the potential is unbounded below on the trial set.
4. `butane_unbounded` and `ethanol_unbounded` instantiate `Result` with
   the same fluid records used for the finite-density comparisons.

From the repository root run `lake build Verification.Mie.Unbounded`
or `lake build Verification` for the whole verification library.
The general theorems use only standard Lean axioms. Concrete numerical
checks additionally trust `native_decide`. The file prints the axiom
dependencies.

This is a result about extrapolating the mathematical model. The vapor
and liquid remain certified minimizers on the previously checked density
ranges, which include $\eta\le0.5$. The finite high-density minima
previously certified outside those ranges are local. The
singular limit supplies no physical phase, optimal cutoff or validation
of the correlations at extreme packing.
