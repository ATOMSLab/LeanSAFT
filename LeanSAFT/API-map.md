# Statistical associating fluid theory

## How to use this map

Two questions guide the project. **What follows from a chosen equation of state?** The first route
starts with molecular data and ends with a binary phase-equilibrium calculation. **How close is that
equation to a specified microscopic fluid?** The second route starts with configurations and ends
with an error estimate. The first route can proceed while the second is still open.

- [Molecules, phases and thermodynamic derivatives](#molecules-and-phases)
- [Soft-SAFT equations and limiting cases](#soft-saft-equations)
- [Binary vapor–liquid equilibrium](#binary-vapor-liquid-equilibrium)
- [Approximation and a small Physlib example](#approximation-and-a-small-physlib-example)
- [Statistical mechanics and dependencies](#foundation-and-dependency-map)
- [Key questions and conjectures](#key-questions-and-conjectures)

Literature sources use braces such as {2}. Lean dependencies use square brackets such as [1].

**Existing upstream** means a named definition or result was located in the pinned Physlib or
Mathlib dependency. **Known result** means a cited mathematical or physical result whose relevant
Lean implementation still needs checking. **Formalization target** means a proposed theorem with
explicit hypotheses. **Model approximation** identifies a step that introduces a closure or
truncation. **Research objective** means a proposed result requiring a literature and feasibility
audit before any novelty or delivery claim.

The upstream references below were checked against the revisions in the current
[lake manifest](../lake-manifest.json). The map proposes theory statements and dependencies.
The [Execution](../Execution/) examples and [Input](../Input/) schema supply separate numerical
and input checks. Each later implementation should link its theorem back to the relevant item.

## Molecules and phases

**TH-01. Scientific data and units.** These are requirements on the mathematics. The Lean
representation, input schema and evaluation strategy remain design questions. Keep a molecular
model distinct from one realization of its positions and orientations in SM-02.

| Object | Information needed | First consistency check |
| --- | --- | --- |
| Species and molecular model | Species identity, optional discrete segment graph, site labels, attachment geometry and allowed bonds | Each site belongs to its molecule. A site can have a direction. A segment can carry several sites. |
| EOS parameter set | Model version, effective segment count, length, energy, association parameters, source, units and fit domain | Positive scales. Ethanol has two association sites and effective $m=1.740$. A fractional $m$ cannot index a discrete graph. |
| Interactions | Unlike segment parameters, compatible site pairs, bond energies and volumes, reference correlations | Exchange symmetry where required. Specify forbidden pairs and any site multiplicities. |
| Mixture and feed | Finite species index, parameter sets and mixing rules, overall amounts and composition | Consistent indices and units. The same species can occur in several phases. |
| Homogeneous phase | Temperature, molecular number density, composition, EOS and any internal solution such as site fractions | Evaluate the domain and internal equations at this phase's own state. A phase label alone cannot select a density root. |
| Phase split | Common conditions, phase amounts, homogeneous states and permitted competitors | Component balances, equilibrium, then a separate stability test. Permuting phase labels preserves the split. |

Use $k_B$ in J/K, $T>0$ in K, $V>0$ in m³ and particle amounts $N_i\ge 0$.
For thermodynamic derivatives treat amounts as real variables. The finite partition function
uses integer particle counts. With Avogadro constant $N_A$ and molar density $c$ in mol/m³,

$$
N=\sum_i N_i>0,\qquad x_i=N_i/N,\qquad
\sum_i x_i=1,\qquad \rho=N/V=N_A c,\qquad \beta=1/(k_BT).
$$

**TH-02. Derivatives of one extensive potential.** For a homogeneous, extensive differentiable
model let $a=A/(Nk_BT)$, with fixed species parameters. One ideal reference uses positive
thermal lengths $\Lambda_i(T)$ including the chosen internal standard states. Use the same
reference in every phase. Set $0\log 0=0$ by continuity in the energy.

$$
a=a^{id}+a^r,\qquad
a^{id}=\sum_i x_i[\log(\rho x_i\Lambda_i^3)-1],\qquad
a^r=a^{seg}+a^{chain}+a^{assoc}.
$$

At interior compositions set $D_i a=\mathrm d_x a[e_i-x]$, a directional derivative tangent
to the composition simplex. This avoids assigning independent variations to all mole fractions.
Keeping the other amounts fixed gives $\partial x_j/\partial N_i=(\delta_{ij}-x_j)/N$.

$$
p=-\left(\frac{\partial A}{\partial V}\right)_{T,N_i}
=\rho k_BT Z,\qquad
Z=1+\rho\,\partial_\rho a^r,\qquad
\frac{\mu_i}{k_BT}=\frac{1}{k_BT}\left(\frac{\partial A}{\partial N_i}\right)_{T,V,N_{j\ne i}}
=a+Z+D_i a .
$$

$$
g=\frac{A+pV}{N}=k_BT(a+Z)=\sum_i x_i\mu_i,\qquad
\log\phi_i=a^r+\rho\,\partial_\rho a^r+D_i a^r-\log Z,\qquad f_i=x_i\phi_i p .
$$

The fugacity expression requires $Z>0$ and uses the ideal gas at the same $T,p,x$ as reference.
Differentiate the composition dependence of the mixing rules and any implicit site solution.
Check $\sum_i x_i D_i a=0$, the ideal limit $\phi_i=1$ and the pure limit $\mu=g$.
On an isotherm of fixed composition with positive slope, test the mechanical response

$$
p_\rho=k_BT[1+2\rho a^r_\rho+\rho^2 a^r_{\rho\rho}],\qquad
\kappa_T=\frac{1}{\rho p_\rho},\qquad
|\hat\rho-\rho_0|\le\frac{|p(\hat\rho)-p_0|}{b}.
$$

Here $p_0$ is a fixed target pressure. The last inequality needs a root $p(\rho_0)=p_0$, both densities in the same interval and
$p_\rho\ge b>0$ throughout it. Endpoint signs and continuity give existence. A spinodal
with $p_\rho=0$ defeats this particular bound. These are **formalization targets** for
[ThermoDerivatives](../ThermoDerivatives/).

**Local implementation.** The [TH-02 proof index](../ThermoDerivatives/README.md)
covers the fixed-inventory response functions, reduced working equations and pure-fluid
reference. Composition derivatives of the reduced mixture energy and the density inversion
bound above remain separate targets.

**One definition per property.** Define each property once, by its meaning, on the extensive
potential $A(T,V,N)$. This is the only basis in which $\mu_i$ is a derivative and not a formula,
and it applies to any system with a Helmholtz energy, including a crystal that has no dilute-gas
limit. State each working equation as a theorem about the reduced form $A=Nk_BT\,a(T,N/V,x)$,
in the variables $(T,\rho,x)$ that SAFT, MIX-01 and the [Input](../Input/) schema use. Add no
second definition in another basis and no molar twin: a molar quantity appears in a statement
as $U/N$. For a closed system $N$ is a fixed parameter. Only $\mu_i$ differentiates in it.

Reference equations of state write the same relations in $\delta=\rho/\rho_c$ and
$\tau=T_c/T$ {17, 18}. Only scale-free operators occur,

$$
\delta\,\partial_\delta=\rho\,\partial_\rho,\qquad
\tau\,\partial_\tau=-T\,\partial_T,\qquad
\tau^2\partial_\tau^2=T^2\partial_T^2+2T\,\partial_T,
$$

so the critical constants cancel and no $(\tau,\delta)$ layer is proposed.

**Property catalogue.** At fixed composition write $a_T=\partial_Ta$,
$a^r_\rho=\partial_\rho a^r$ and so on, with $a$ the complete reduced energy, ideal part
included. Besides $p_\rho$ above set

$$
p_T=\left(\frac{\partial p}{\partial T}\right)_{\rho}
=\rho k_B[1+\rho a^r_\rho+\rho T a^r_{\rho T}],\qquad
\varrho=\rho\sum_i x_iM_i/N_A ,
$$

where $M_i$ are molar masses and $\varrho$ is the mass density. The rows follow
{17, Eqs. 56–78} and {18, Eqs. 27–47}, which list the same relations.

| Property | Definition on $A(T,V,N)$ | Working equation in $(T,\rho)$ | {17} / {18} |
| --- | --- | --- | --- |
| Pressure | $p=-(\partial A/\partial V)_{T,N}$ | $p=\rho k_BT(1+\rho a^r_\rho)$ | 56 / 27 |
| Entropy | $S=-(\partial A/\partial T)_{V,N}$ | $S/(Nk_B)=-a-Ta_T$ | 60 / 30 |
| Internal energy | $U=A+TS$ | $U/(Nk_BT)=-Ta_T$ | 58 / 28 |
| Enthalpy | $H=U+pV$ | $H/(Nk_BT)=-Ta_T+Z$ | 59 / 29 |
| Gibbs energy | $G=A+pV$ | $G/(Nk_BT)=a+Z$ | 61 / 31 |
| Isochoric heat capacity | $C_V=(\partial U/\partial T)_{V,N}$ | $C_V/(Nk_B)=-2Ta_T-T^2a_{TT}$ | 62 / 32 |
| Isobaric heat capacity | $C_p=(\partial H/\partial T)_{p,N}$ | $C_p=C_V+TV\alpha_p^2K_T$ | 63 / 33 |
| Isothermal compressibility and bulk modulus | $\kappa_T=-(\partial V/\partial p)_{T,N}/V$, $K_T=1/\kappa_T$ | $K_T=\rho p_\rho$ | 77, 78 / 46, 47 |
| Isentropic compressibility and bulk modulus | $\kappa_S=-(\partial V/\partial p)_{S,N}/V$, $K_S=1/\kappa_S$ | $K_S=K_TC_p/C_V$ | 75, 76 / 44, 45 |
| Thermal expansion | $\alpha_p=(\partial V/\partial T)_{p,N}/V$ | $\alpha_p=p_T/(\rho p_\rho)$ | 74 / 43 |
| Speed of sound | $v_s^2=(\partial p/\partial\varrho)_{S,N}$ | $v_s^2=K_S/\varrho$ | 64 / 34 |
| Joule–Thomson coefficient | $\mu_{JT}=(\partial T/\partial p)_{H,N}$ | $\mu_{JT}=V(T\alpha_p-1)/C_p$ | 71 / 40 |

Three further rows are relative to the ideal gas. They need the reduced form and the split
$a=a^{id}+a^r$, and they have no meaning for a system without a dilute-gas limit.

| Property | Definition | Working equation in $(T,\rho)$ | {17} / {18} |
| --- | --- | --- | --- |
| Compressibility factor | $Z=pV/(Nk_BT)$ | $Z=1+\rho a^r_\rho$ | 57 / 27 |
| Fugacity coefficient, one component | $k_BT\log\phi=\mu-\mu^{id}(T,p)$ | $\log\phi=a^r+Z-1-\log Z$ | 65 / — |
| Second and third virial coefficients | $Z=1+B_2\rho+B_3\rho^2+o(\rho^2)$ | $B_2=\lim_{\rho\to0}a^r_\rho$, $B_3=\lim_{\rho\to0}a^r_{\rho\rho}$ | 66, 67 / 35, 36 |

The fugacity row is the one-component case of the mixture expression above. $B_2$ is the
coefficient to compare with the microscopic one in SM-05. The split is canonical only if the
ideal reference is the model's own dilute limit: $a^r$, $\rho a^r_\rho$ and $D_ia^r$ tend to
zero as $\rho\to0$ at fixed $T$ and $x$. State that as a hypothesis. Without it $\log\phi_i$
is fixed only up to a function of temperature. A species that dissociates on dilution, counted
in undissociated units, has no such reference.

**Two layers.** The first-column definitions, the identities for $C_p$, $K_S$, $\alpha_p$,
$v_s$ and $\mu_{JT}$ in terms of $(T,V)$ derivatives of $A$, and the Maxwell relation
$(\partial S/\partial V)_T=(\partial p/\partial T)_V$ hold for any $A$ that is twice
continuously differentiable at the state, under nondegeneracy hypotheses such as
$(\partial p/\partial V)_T\ne0$. They assume no ideal reference, no extensivity and no
particular substance, so they also describe an Einstein or Debye crystal. Hypotheses in this
layer describe the regularity of the state and never the substance. It is a candidate for
Physlib's thermodynamics. No upstream change is assumed. The second column, $Z$, $\phi_i$ and
the virial coefficients form a second layer on the reduced form and the ideal reference. Keep
it free of any SAFT model, since it serves every Helmholtz-explicit equation of state.

**Input needed.** $p$, $Z$, $\phi_i$, $K_T$, $\alpha_p$, $B_2$ and $B_3$ depend on $a^r$ alone.
$S$, $U$, $H$ and the heat capacities contain $a_T$ or $a_{TT}$, and therefore
$T\Lambda_i'/\Lambda_i$ and its derivative, which is the ideal-gas heat capacity of each
species. $K_S$, $v_s$ and $\mu_{JT}$ inherit that through $C_p$ and $C_V$. A SAFT model
supplies only $a^r$, and neither the EOS parameter set in TH-01 nor the [Input](../Input/)
schema carries an ideal-gas heat capacity. Every row can be proved for a general $a$. The
caloric rows can be evaluated for a SAFT fluid only after that input is added.

**Left out.** The expansion coefficients $-(V/p)(\partial p/\partial V)_S$ and
$-(V/p)(\partial p/\partial V)_T$ {17, Eqs. 72–73} divide by the pressure and are undefined at
$p=0$, a state a condensed phase can occupy. $K_S$ and $K_T$ carry the same information.
$(\partial^2p/\partial\rho^2)_T$ {17, Eq. 69} needs a third derivative of $A$ and belongs with
critical points. Saturation heat capacity, heat of vaporization and the Hugoniot curve
{17, Table 16; 18, Sec. 4.8} are properties of a coexistence curve or a shock and belong with
VLE-01 or later. Derivatives of a fitted $\alpha^0$ or $\alpha^r$ are specific to that model.
The catalogue rows are **formalization targets** for [ThermoDerivatives](../ThermoDerivatives/).

**TH-03. Calculus behind the derivatives.** TH-02 rests on four facts about partial derivatives
that hold for any differentiable model and make no reference to SAFT. State each with smoothness
assumed at the state only. $\log V$ and $1/V$ are not smooth at $V=0$, so a hypothesis of
smoothness on the whole space excludes even the ideal gas. Write $\partial_v f$ for the
derivative of $f$ along a direction $v$ of a real normed space.

$$
\partial_w\partial_v f(u)=\partial_v\partial_w f(u)
\quad\text{for } f \text{ of class } C^2 \text{ at } u,
\qquad
\mathrm dA=-S\,\mathrm dT-p\,\mathrm dV+\sum_i\mu_i\,\mathrm dN_i .
$$

With $u=(T,V,N)$ and coordinate directions, the first identity gives every Maxwell relation.
Two of the three below differentiate in the amounts, which form a vector variable. A lemma for
functions of two real variables therefore covers only the first.

$$
\left(\frac{\partial S}{\partial V}\right)_{T,N}
=\left(\frac{\partial p}{\partial T}\right)_{V,N},\qquad
\left(\frac{\partial\mu_i}{\partial V}\right)_{T,N}
=-\left(\frac{\partial p}{\partial N_i}\right)_{T,V,N_{j\ne i}},\qquad
\left(\frac{\partial\mu_i}{\partial N_j}\right)_{T,V}
=\left(\frac{\partial\mu_j}{\partial N_i}\right)_{T,V}.
$$

Properties at constant pressure, entropy or enthalpy need the derivative of one state function
against another at constant a third. On a two-variable slice $(x,y)$ of the state, define it by
Jacobians.

$$
\left(\frac{\partial f}{\partial g}\right)_h
=\frac{\partial(f,h)}{\partial(x,y)}\bigg/\frac{\partial(g,h)}{\partial(x,y)},\qquad
\frac{\partial(f,g)}{\partial(x,y)}=f_xg_y-f_yg_x,\qquad
\left(\frac{\partial f}{\partial g}\right)_h\left(\frac{\partial g}{\partial h}\right)_f
\left(\frac{\partial h}{\partial f}\right)_g=-1 .
$$

| Item | Upstream at the pinned revisions | Task |
| --- | --- | --- |
| 1. Directional derivatives commute at a point | **Existing upstream** in part. Mathlib proves symmetry of the second derivative at a point. [6] Physlib's curried form assumes $C^2$ everywhere. [7] Physlib derives the directional form afresh in eight places, [7,8] among them. | **Formalization target.** The directional form above, then curried and scalar corollaries. |
| 2. Partials of a $C^{m+1}$ function are $C^m$ at a point | Mathlib has this for the Fréchet derivative. Physlib's versions for slices of a curried function assume $C^2$ everywhere. [7] | **Formalization target.** Slice versions at a point. Since $p$ and $S$ are already derivatives of $A$, every second-derivative property needs this. |
| 3. Total differential in three arguments | Physlib splits the derivative over two of three arguments. [8] | **Formalization target.** The full splitting over $(T,V,N)$. |
| 4. Derivative at constant $h$ | None located. Mathlib supplies the bivariate implicit function. [9] | **Formalization target.** Prove that it is the rate of $f$ against $g$ along a level curve of $h$, that such a curve parametrized by $g$ exists when $\partial(g,h)/\partial(x,y)\ne0$, and the reciprocal, chain and triple-product rules. |

**Local implementation.** [Calculus.lean](../ThermoDerivatives/Calculus.lean) proves the
four items above, including local existence of the constrained curve for a nonzero Jacobian.
`fixed_second` reduces $(\partial f/\partial x)_y$ to $f_x$.
[Examples.lean](../ThermoDerivatives/Examples.lean) checks the ideal term at positive volume
and species amounts with positive, locally $C^2$ thermal lengths. It also treats a regular
van der Waals isobar and the obstruction at the critical point.

**Where this lives.** Items 1 to 3 fill gaps in Physlib's mathematics section, and item 1 a gap
in Mathlib. Item 4 is new. Two routes are open. Build them in
[ThermoDerivatives](../ThermoDerivatives/) and offer them upstream later, or contribute them
first and build on the result. Stating items 1 to 3 for general normed spaces, with hypotheses
at a point, keeps both open: the same statements serve the mixture identities here and could move
upstream unchanged. Physlib's draft
[thermodynamics foundation](https://github.com/leanprover-community/physlib/pull/1365) derives
the partials of $S(U,V,N)$, their total differential and Euler's relation by hand for one
function, so items 2 and 3 should be coordinated with it before any proposal. No upstream
change is assumed.

## Soft-SAFT equations

**EOS-01. Hard-sphere check.** Start with Carnahan–Starling {10}. For spheres of diameter $d>0$
and packing fraction $0\le\eta=\pi\rho d^3/6<1$, check the derivative and dilute limit.

$$
a^r_{CS}=\frac{4\eta-3\eta^2}{(1-\eta)^2},\qquad
1+\eta\,\frac{d a^r_{CS}}{d\eta}
=\frac{1+\eta+\eta^2-\eta^3}{(1-\eta)^3}=Z_{CS},\qquad Z_{CS}(0)=1.
$$

This is an independent reference test. The soft-SAFT recipe below already includes repulsion
in the Lennard–Jones (LJ) reference. Adding the hard-sphere contribution again would double count it.

**MIX-01. One-fluid approximation.** Use symmetric positive factors $\eta_{ij},\xi_{ij}$
with unit diagonals, lengths $\sigma_i>0$, energies $\epsilon_i>0$ and $m_i>0$.
The size factor here is unrelated to the packing fraction above. For the generalized
Lorentz–Berthelot rules {11, Eqs. 2–3} and the segment-weighted convention of Julia's
`vdw1f` function, define

$$
\sigma_{ij}=\eta_{ij}\frac{\sigma_i+\sigma_j}{2},\qquad
\epsilon_{ij}=\xi_{ij}\sqrt{\epsilon_i\epsilon_j},\qquad
\bar m=\sum_i x_i m_i,\qquad w_i=x_i m_i/\bar m,
$$

$$
\bar\sigma^3=\sum_{ij}w_iw_j\sigma_{ij}^3,\qquad
\bar\epsilon=\frac{\sum_{ij}w_iw_j\sigma_{ij}^3\epsilon_{ij}}{\bar\sigma^3},\qquad
t=\frac{k_BT}{\bar\epsilon},\quad r=\rho\bar\sigma^3,\quad
s=\bar m r,\quad p^*=\frac{p\bar\sigma^3}{\bar\epsilon}.
$$

The sums count ordered pairs. Check positive denominators, invariance under relabeling and
recovery of the pure parameters at a simplex vertex. Each phase has its own reduced scales.
**Match dimensional pressure and temperature across phases.** Comparing their reduced values
directly can give a different equilibrium problem.

**EOS-02. LJ reference.** The microscopic pair potential at distance $R>0$ is
$u(R)=4\epsilon[(\sigma/R)^{12}-(\sigma/R)^6]$. The Johnson–Zollweg–Gubbins (JZG)
correlation {12, Tables 5–7 and 10} approximates the thermodynamics of that fluid.
For $t>0$, let $a_i(t),b_i(t)$ denote its tabulated coefficient functions and $D=e^{-3s^2}$.
The residual Helmholtz energy per segment below is in units of $\bar\epsilon$.

$$
G_1=(1-D)/6,\qquad G_{j+1}=(2jG_j-Ds^{2j})/6,\qquad
U(t,s)=\sum_{i=1}^8 a_i(t)\frac{s^i}{i}+\sum_{j=1}^6 b_j(t)G_j .
$$

$$
p^*_{LJ}=st+\sum_{i=1}^8 a_i(t)s^{i+1}
+D\sum_{j=1}^6 b_j(t)s^{2j+1},\qquad
a^{seg}=\bar m\,U/t,\qquad s^2 U_s=p^*_{LJ}-st .
$$

For transcription, let $q_1,\ldots,q_{32}$ be the fitted constants in Table 10 of {12}.
The two coefficient vectors in the review convention are

$$
\begin{aligned}
a_1&=q_1t+q_2\sqrt t+q_3+q_4/t+q_5/t^2,&
a_2&=q_6t+q_7+q_8/t+q_9/t^2,\\
a_3&=q_{10}t+q_{11}+q_{12}/t,& a_4&=q_{13},\\
a_5&=q_{14}/t+q_{15}/t^2,&a_6&=q_{16}/t,\\
a_7&=q_{17}/t+q_{18}/t^2,&a_8&=q_{19}/t^2 .
\end{aligned}
$$

$$
\begin{aligned}
b_1&=q_{20}/t^2+q_{21}/t^3,&b_2&=q_{22}/t^2+q_{23}/t^4,\\
b_3&=q_{24}/t^2+q_{25}/t^3,&b_4&=q_{26}/t^2+q_{27}/t^4,\\
b_5&=q_{28}/t^2+q_{29}/t^3,&b_6&=q_{30}/t^2+q_{31}/t^3+q_{32}/t^4 .
\end{aligned}
$$

Prove $G'_j=Ds^{2j-1}$ by induction, then
recover the residual pressure. Record the fit range separately from algebraic well-definedness.

**EOS-03. Chain formation.** Use the raw tangent-contact fit {13, Eq. 9 and Table 1}
and the one-fluid chain convention {14, Eq. 4}. Require $g_c>0$ throughout a proof interval.

$$
g_c(t,s)=1+\sum_{i=1}^5\sum_{j=0}^4 c_{ij}s^i t^{-j},\qquad
a^{chain}=(1-\bar m)\log g_c,\qquad
Z_{chain}=(1-\bar m)s\,\frac{\partial_s g_c}{g_c}.
$$

At $\bar m=1$ the chain term vanishes. The review code and Julia agree on the coefficients.
Two contact entries (printed indices 4,5 and 5,2) still need visual verification against the
original table. Preserve the coefficient version in any certificate.

**WT-01. Association.** For each species use a finite set of individual sites $S_i$.
Let $X_i^A$ be the unbonded fraction at site $A$. Use finite nonnegative strengths
$\Delta_{ij}^{AB}$ in volume units, zero for forbidden bonds. If sites are grouped by type,
insert multiplicities in both sums. A reference construction integrates a bond Mayer factor
against a specified pair correlation, with normalized orientations as in SM-05.

$$
\Delta_{ij}^{AB}=\int g_{ij}^{ref}(1,2)
\left[e^{-\beta u_{ij}^{AB}(1,2)}-1\right]\,d^3R\,d\nu_i\,d\nu_j .
$$

This choice requires the reference model, patch geometry and factorization assumptions of
WT-02. The adopted TPT1 equations {2,3} are

$$
X_i^A=\left(1+\rho\sum_j x_j\sum_{B\in S_j} X_j^B\Delta_{ij}^{AB}\right)^{-1},
\qquad
a^{assoc}=\sum_i x_i\sum_{A\in S_i}\left(\log X_i^A-\frac{X_i^A}{2}+\frac12\right).
$$

For pure ethanol use one site of each kind and only reciprocal cross-bonding. In the
[external review implementation](https://github.com/ismailalkhatib44-del/LeanSAFT-ethanol-review/blob/codex/ethanol-review/LeanSAFT/AssociationEvaluation.lean)
the fitted integral and coupling are

$$
I(t,s)=\frac{1}{38400}\sum_{i,j=0}^4 B_{ij}s^i t^j,\qquad
C=4\pi\frac{\kappa}{\sigma^3}\left(e^{\epsilon_{HB}/(k_BT)}-1\right),\qquad
K=\rho\Delta=r C I(t,mr).
$$

Here $\kappa$ is a volume. This normalization belongs to the encoded fit. Require $K\ge0$.
Subtract the two balances $X_A+KX_AX_B=X_B+KX_AX_B=1$ and solve on $(0,1]$.

$$
X_A=X_B=X=\frac{2}{1+\sqrt{1+4K}},\qquad
a^{assoc}=2\log X-X+1,\qquad
\partial_r a^{assoc}=-X^2 C(I+sI_s).
$$

For $K=0$ recover $X=1$ and zero association energy. For general networks write the balances
as $H(X,T,\rho,x)=0$. A differentiable local solution needs, for example, a continuously
differentiable $H$ and invertible site Jacobian $H_X$. Then $H_X X_q=-H_q$ for a state
coordinate $q$. Global existence and uniqueness need their own argument.

**EOS-04. Assemble and check.** At fixed temperature and composition the complete pressure is

$$
p^*=rt+(p^*_{LJ}-st)+rt Z_{chain}+tr^2\partial_r a^{assoc}.
$$

The ideal term counts molecules once. An empty site set removes association. With one segment
and no sites the LJ pressure is recovered. The
[ethanol certificate](https://github.com/ismailalkhatib44-del/LeanSAFT-ethanol-review/blob/codex/ethanol-review/LeanSAFT/EthanolSaturation.lean)
uses $310.5$ K, $t=3105/2348$, $m=1.740$, $\sigma=3.635$ Å, $\epsilon/k_B=234.8$ K,
$\epsilon_{HB}/k_B=3387$ K and $\kappa=2641$ Å³ {15, Table 4.10}. It checks one
equal-Gibbs pressure in $[0.0002297,0.0002307]$ in reduced units on the specified vapor and
liquid windows. Its scope excludes global competition outside those windows. Porting these
definitions and proofs to this repository remains a separate task.

## Binary vapor-liquid equilibrium

**VLE-01. Fixed-temperature bubble point.** Choose species 1 as n-butane and species 2 as
n-pentane. Use the Pàmies–Vega parameters {15, Table 4.1} and set both unlike factors to
one as an illustrative baseline. Use the raw JZG and chain fits with crossover, association and
polar terms off. No binary parameter has been fitted here.

| Species | $m_i$ | $\sigma_i$ (Å) | $\epsilon_i/k_B$ (K) |
| --- | ---: | ---: | ---: |
| n-Butane | 2.134 | 3.871 | 237.7 |
| n-Pentane | 2.497 | 3.901 | 246.6 |

Fix $T=320$ K and liquid composition $x=(1/2,1/2)$. Seek $p>0$, $\rho_L>\rho_V>0$
and $0<y_1<1$ with $y=(y_1,1-y_1)$. For a binary phase with first fraction $u$, the two
composition terms in TH-02 reduce to $(1-u)\partial_u a$ and $-u\partial_u a$.
Recompute MIX-01 at $x$ and at $y$. The four residuals to enclose are

$$
\begin{aligned}
p(T,\rho_L,x)-p&=0, & p(T,\rho_V,y)-p&=0,\\
\log(x_1\phi_1^L)-\log(y_1\phi_1^V)&=0, &
\log(x_2\phi_2^L)-\log(y_2\phi_2^V)&=0 .
\end{aligned}
$$

At common $T,p$ the last two equations express $\mu_i^L=\mu_i^V$ for each component.
Equating the two average Gibbs energies would generally be wrong for different compositions.

**Numerical proposal for review.** Julia SoftSAFTBackend 0.3.0-dev.2 returned
$p=294515.41462$ Pa. The largest absolute log-fugacity residual was $8.47\times10^{-12}$
before rounding. A separate evaluation of the displayed Helmholtz equations with complex-step
derivatives reproduced the pressure within $0.001$ Pa. Both calculations use floating point.

| Phase | n-Butane fraction | n-Pentane fraction | $c$ (mol/m³) | $s$ | $t$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Liquid | 0.500000000 | 0.500000000 | 8788.746923 | 0.719838 | 1.319565 |
| Vapor | 0.741209905 | 0.258790095 | 119.161033 | 0.009337 | 1.331748 |

<details>
<summary>Replay in the external Julia engine with SoftSAFTBackend available</summary>

```julia
using SoftSAFTBackend
# make_model initializes the size and energy factors to unity.
b = Component{Float64}(name="n-butane",m=2.134,sigma_A=3.871,epsilon_K=237.7,molecular_weight_g_mol=58.1222)
c = Component{Float64}(name="n-pentane",m=2.497,sigma_A=3.901,epsilon_K=246.6,molecular_weight_g_mol=72.1488)
model=make_model([b,c];options=SoftSAFTBackend.EosOptions{Float64}(eos_model="soft_saft",chain_cavity="blas_vega",crossover_mode="off"))
q = bubble_pressure(model, 320.0, [0.5, 0.5];
    pressure_guess=300000.0, initialK=[1.5, 0.5], tol=1e-10, maxiter=80)
@assert q.status == "converged"
@show q.p_Pa q.x q.y q.liquid.rho q.vapor.rho q.maxFugacityResidual
```

This external example requires the corresponding Julia engine. The four mathematical residuals
above specify the test independently of the solver. No Julia dependency is required for Lean.

</details>

A first **formalization target** is existence and local uniqueness in a box around the
proposal. Check all fit domains, ordered density windows, positive contact and compressibility
factors, and enclose the full residual Jacobian. For instance, with dimensionless scaled
coordinates, residual vector $F$, closed nonempty box $B$ and invertible matrix $M$, prove

$$
h(u)=u-MF(u),\qquad h(B)\subseteq B,\qquad
\sup_{u\in B}\|I-M\,\mathrm dF(u)\|\le q<1 .
$$

Continuous differentiability on a neighborhood of the box makes this a contraction in a
compatible norm. A fixed point is a zero of $F$ and the distance to it is at most
$\|MF(u)\|/(1-q)$ for $u\in B$. This is a proposed certificate. No box has been proved here.

**VLE-02. From a tie line to a flash.** At fixed $T,p$ and feed composition $z$, add the
vapor fraction $\lambda$ and solve for both compositions. In a binary one material balance
is independent. For the tie line above, choosing $\lambda=1/2$ constructs a feed with
$z_1\simeq0.6206049524$. This is a balance check on the bubble solution.

$$
z_i=(1-\lambda)x_i+\lambda y_i,\qquad
K_i=y_i/x_i=\phi_i^L/\phi_i^V,\qquad
\sum_i\frac{z_i(K_i-1)}{1+\lambda(K_i-1)}=0.
$$

For fixed positive $K_i$ the derivative of the last sum is
$-\sum_i z_i(K_i-1)^2/[1+\lambda(K_i-1)]^2$. It is strictly negative if an active
component has $K_i\ne1$. Endpoint signs then decide whether an interior root exists.
This scalar uniqueness argument holds for fixed ratios. In the full EOS problem the ratios
depend on the unknown phases. Handle vanishing phases, absent species, azeotropes and critical
coalescence separately. For a pure fluid the balances do not determine the vapor fraction at saturation.

**VLE-03. Global stability within a stated domain.** Fix $T,p$ and a class of allowed
homogeneous states, including every permitted density branch and boundary composition.
For each admissible split with phase fractions $\lambda_\alpha$ and compositions $w^\alpha$,

$$
\lambda_\alpha\ge0,\qquad \sum_\alpha\lambda_\alpha=1,\qquad
\sum_\alpha\lambda_\alpha w^\alpha=z,\qquad
g_{split}=\sum_\alpha\lambda_\alpha g_\alpha .
$$

A sufficient certificate is a common vector $\mu^\star$ giving equality for each proposed
phase and a supporting plane for every allowed trial state $b$ {16}.

$$
g_b-w^b\cdot\mu^\star\ge0
\quad\Longrightarrow\quad
g_{split}\ge z\cdot\mu^\star=g_{candidate}.
$$

Multiply the trial inequalities by their phase fractions and use the feed balance. The difficult step is verifying the inequality over
the entire declared domain. Include single phases and competing liquid branches. Use limiting
energies and one-sided optimality conditions at absent components. Positive density slopes alone
test only mechanical stability. The binary calculation above has no global stability certificate.

## Approximation and a small Physlib example

**AP-01. What does an error claim mean?** Fix a state space, domain $D$, physical units, a
reference quantity $f$, an approximation $\tilde f$ and a nonnegative error function $E_0$.
The first proposition to discuss with Physlib is the ordinary pointwise inequality

$$
\forall u\in D,\qquad |f(u)-\tilde f(u)|\le E_0(u).
$$

State separately which derivatives exist and which norms and coordinates are used. On a
common domain, bounds add by the triangle inequality. A downstream Lipschitz map with constant
$L$ multiplies the bound by $L$ if both values lie in its domain. Relative bounds require a
nonzero reference. An asymptotic order needs a limit, and a usable finite bound needs constants.

| Source of discrepancy | What needs evidence |
| --- | --- |
| Microscopic fluid to TPT1 | Control of omitted correlations or diagrams for the chosen model and state domain |
| Reference and contact fits | Data, coefficient versions, fit range and independent bounds if claimed. Sample residuals describe only the sample. |
| Encoded real equations to their solution | Existence, branch selection, uniqueness scope and residual-to-state bounds |
| Real evaluation to floating point | Enclosures or a rounding analysis for each operation if a certified numerical guarantee is required |

For the same ideal reference and state, let $e=a^r-\tilde a^r$ with
$|e|\le E_0$, $|\partial_\rho e|\le E_\rho$ and $|D_i e|\le E_i$.
TH-02 gives the following exact implications.

$$
|p-\tilde p|\le k_BT\rho^2 E_\rho,\qquad
|\mu_i-\tilde\mu_i|\le k_BT(E_0+\rho E_\rho+E_i).
$$

A bound on $|e|$ alone cannot supply the others. For example,
$e_n(u)=\sin(n^2u)/n$ tends uniformly to zero but $e'_n(0)=n$.
To control a pressure slope include second derivatives. To control a phase boundary also
quantify how far the relevant equations are from singularity.

**AP-02. Proposed Physlib pilot.** Start with the existing two-state ensemble [4] at energies
$-h,+h$, $h\in\mathbb R$, and set $\theta=k_BT>0$. Its partition function gives

$$
Z_2=2\cosh(h/\theta),\qquad F(h)=-\theta\log Z_2,\qquad
F_2(h)=F(0)-\frac{h^2}{2\theta}.
$$

Prove the quadratic response and a bound on its derivative. For all real $h$ the proposed
estimates are

$$
0\le F(h)-F_2(h)\le\frac{h^4}{12\theta^3},\qquad
|F'(h)-F_2'(h)|\le\frac{|h|^3}{3\theta^3}.
$$

For $v\ge0$, integrate $0\le 1-\tanh'(v)=\tanh^2(v)\le v^2$ once for the response
and again for the energy. Extend by symmetry. Alternatively use Mathlib's Taylor remainder [5]
for the absolute error and prove the sign separately. Check equality at $h=0$ and report the
dimensionless regime $|h|/\theta\ll1$ where the approximation is useful.

Ask the Physlib community whether a domain-indexed inequality and ordinary lemmas suffice,
how to express physical units and derivative bounds, and where this example belongs. The first
upstream proposal could contain just the two-state estimates and their physical interpretation.
A generic abstraction should earn its place through reuse in PT-01. No upstream change is assumed.

## Foundation and dependency map

The arrows connect related tasks. They do not assert that every dependency has been proved. A microscopic bond model must be
fixed before a statement about its exact free energy or approximation error has a meaning.

```mermaid
flowchart TD
    P["SM-01 finite Gibbs ensemble and relative entropy"] --> D["PT-01 reference perturbation identities"]
    M["SM-02 molecular configurations and stability"] --> Z["SM-03 finite-volume partition function"]
    Z --> G["SM-04 finite Mayer graph expansion"]
    G --> V["SM-05 second virial coefficient"]
    G --> C["SM-06 connected graphs and tree bounds"]
    C --> L["SM-07 convergence and thermodynamic limit"]
    M --> W["WT-02 Wertheim assumptions and resummation"]
    G --> W
    W --> A["WT-01 mass action and TPT1 free energy"]
    D --> R["RS-01 controlled approximation error"]
    L --> R
    W --> R
    P --> F["DFT-01 constrained search and density functionals"]
    H["TH-01 species and phase data"] --> T["TH-02 thermodynamic derivatives"]
    K["TH-03 calculus of partial derivatives"] --> T
    H --> X["MIX-01 mixing rules"]
    X --> J["EOS-02 LJ reference"]
    J --> E["EOS-04 molecular pressure"]
    Y["EOS-03 chain contact"] --> E
    X --> Y
    A --> E
    T --> E
    T --> S["EOS-01 hard-sphere check"]
    E --> B["VLE-01 binary bubble point"]
    B --> I["VLE-02 phase split"]
    I --> Q["VLE-03 global stability"]
    AP["AP-01 error bounds"] --> AT["AP-02 two-state pilot"]
    AP --> R
    AP --> U["RS-02 coexistence sensitivity"]
    T --> U
```

### What is known and what must be justified

| Subject | What is established | Task for this map |
| --- | --- | --- |
| Ensembles and free energy | Physlib defines canonical ensembles, Boltzmann measures, and Helmholtz free energy, with associated thermodynamic results. [1] | Reuse the existing normalization and temperature conventions, then state the hypotheses needed by a molecular model. |
| Relative entropy | Mathlib has Gibbs' inequality and the zero-divergence criterion for finite measures. [2] | Connect the probability result to a finite Gibbs free-energy identity in SM-01. |
| Partial derivatives | Mathlib proves symmetry of the second derivative at a point and a bivariate implicit function theorem. Physlib has curried and product forms for functions smooth everywhere. [6,7,8,9] | State the forms TH-02 uses at a point in TH-03, for a vector of amounts as well as for real variables. |
| Stable short-range fluids | Rigorous thermodynamic-limit results exist under suitable stability, decay, boundary, and state hypotheses. {4} | Select a precise theorem and ensemble for SM-07. A finite-volume definition alone leaves this limit to be proved. |
| Mayer and virial expansions | Known convergence bounds for stable, tempered pair potentials use graph identities and tree bounds. {5} | Formalize the finite graph algebra first, then the analytic bounds for a chosen interaction class. |
| Wertheim TPT1 | The published construction provides association and chain approximations with specified bonding and reference-correlation assumptions. {2,3} | Record each exact identity and each approximation in WT-02. A closed expression for TPT1 leaves its accuracy against the microscopic model to be established. |
| Classical density functionals | A constrained search over distributions with a specified density gives a variational formulation. Representability and universal bounds have rigorous treatments. {6,7} | Use these as later theory targets with their precise canonical or grand-canonical assumptions. |

### First formalization tasks

**SM-01. Finite Gibbs variational principle.** Start with a nonempty finite set of allowed
microstates $\Omega$, a finite real energy $E$ on that set, and $T>0$. Define

$$
Z=\sum_{\omega\in\Omega}e^{-\beta E(\omega)},\quad
P_{eq}(\omega)=e^{-\beta E(\omega)}/Z,\quad F_{eq}=-k_BT\log Z,\quad
\mathcal F_T[Q]=\sum_{\omega\in\Omega}Q(\omega)[E(\omega)+k_BT\log Q(\omega)] .
$$

Prove $Z>0$ and normalization. For every probability distribution $Q$, with the continuous
extension of $q\log q$ at zero, prove

$$
\mathcal F_T[Q]-F_{eq}=k_B T\,D_{KL}(Q\Vert P_{eq})\geq0.
$$

This is a **known result** and a **formalization target**, using [1,2]. The first acceptance
criterion is an identity for every admissible Q and equality exactly at Q = P_eq. This supplies
a reusable foundation for reference-fluid bounds and the information interpretation of free
energy. Extension to continuous configurations requires absolute continuity, integrability, and
a fixed reference measure.

**SM-02. A small associating microscopic model.** Specify identical hard spheres with two
finite-range, finite-depth attractive sites and an explicitly normalized orientation measure.
Fix the patch geometry and whether it enforces single bonding at each site and excludes two
bonds between the same molecular pair. These are geometric claims to prove or explicit
restrictions in the chosen model. Allow association rings in the microscopic state space unless
the model explicitly excludes them. Record every such restriction.

First prove a finite-valence stability bound under the stated assumptions. If each of S sites can
belong to at most one bond, each bond energy is at least -epsilon_max, and the remaining energy
is nonnegative, then U_N >= -(S epsilon_max/2) N. This elementary bound is a **formalization
target**. Adding an attractive dispersion reference requires its own stability bound.

**SM-03. Finite-volume partition function.** Use the admissible configurations of SM-02.
Define the configurational integral with the N! factor, length normalization, and orientation
measure explicit. Handle hard-core exclusion with an admissibility indicator or an extended
energy. For a container $\Lambda$, allowed set $\mathcal A_N$, thermal length
$\ell_T$ and normalized orientation measure $\nu$, one normalization is

$$
Z_N=\frac{1}{N!\ell_T^{3N}}\int_{\mathcal A_N\subseteq(\Lambda\times\mathcal O)^N}
e^{-\beta U_N}\prod_{i=1}^N d^3r_i\,d\nu(\omega_i),\qquad
F_N=-k_BT\log Z_N .
$$

For finite volume, stability gives an integrable upper bound on the Boltzmann weight.
Prove positive measure of a nonempty set of allowed configurations with finite energy to obtain
Z_N > 0. Packing restrictions can make Z_N vanish, so specify the allowed N and container.
State how kinetic and rotational factors enter the physical partition function.

**SM-04. Finite Mayer identity.** For finitely many labeled particles in a pair-additive model,
define f_ij = exp(-beta u_ij) - 1, with f_ij = -1 on hard-core overlap. Prove the finite identity

$$
\prod_{i<j}(1+f_{ij})=\sum_{G\subseteq K_N}\prod_{\{i,j\}\in E(G)} f_{ij}.
$$

This is finite graph algebra and a **known result**. [3] supplies finite graph definitions.
First accept a theorem for arbitrary real edge weights, together with the empty-graph case and
one small exact example. No infinite-series convergence is needed for this identity. Any
additional model-wide admissibility constraint must be accounted for before identifying the
product with the full Boltzmann weight.

**SM-05. An exact dilute check.** For a translation-invariant rigid-molecule pair model with
normalized orientation measure nu and an integrable Mayer function, define the second virial
coefficient by

$$
B_2(T)=-\frac12\int_{\mathbb R^3\times\mathcal O^2}
\bigl(e^{-\beta u(r,\omega_1,\omega_2)}-1\bigr)
\,dr\,d\nu(\omega_1)\,d\nu(\omega_2).
$$

The connection to the density expansion of pressure requires the corresponding convergence and
inversion hypotheses. First check the hard-sphere limit and isolate a specified patch contribution.
For hard spheres of diameter $d$, the overlap ball gives $B_2^{HS}=2\pi d^3/3$.
Then compare this microscopic coefficient with the coefficient implied by the chosen TPT1
formula. Any mismatch should be traced to the stated reference or bonding approximation.
Integral certificates require a separate validated numerical method.

**PT-01. Reference-fluid perturbation.** After SM-01, take $E_\lambda=E_0+\lambda W$ on a common
finite microstate set. With $\langle\cdot\rangle_\lambda$ the associated Gibbs expectation, prove

$$
F'(\lambda)=\langle W\rangle_\lambda,\qquad
F''(\lambda)=-\beta\operatorname{Var}_\lambda(W),\qquad
0\le F(0)+\lambda\langle W\rangle_0-F(\lambda)
\le\frac{\beta\lambda^2}{8}(\max W-\min W)^2 .
$$

The variance is at most one quarter of the squared range. Integrate twice and recover the
Gibbs–Bogoliubov inequality at $\lambda=1$. This is a finite example of AP-01.
These are **known results** with finite-sum proofs. For continuous fluids, add the required
differentiation and integrability hypotheses, and the support conditions for a variational bound.
A Barker-Henderson-style truncation subsequently needs bounds on the Taylor remainder and on any
approximate reference correlations. {9}

### Larger formalization targets

**SM-06. Connected graphs and tree bounds.** Start with an exact finite identity for a specified
partition scheme on connected graphs, following the Penrose construction. Its tree expression
retains correction factors. For labeled spanning trees $\tau$, let the edge intervals
$[\tau,R(\tau)]$ partition the connected graphs $\mathcal C_N$ on a fixed nonempty vertex
set. Expanding the optional edges gives

$$
\sum_{G\in\mathcal C_N}\prod_{e\in E(G)} f_e
=\sum_{\tau}\left(\prod_{e\in E(\tau)}f_e\right)
\prod_{e\in E(R(\tau))\setminus E(\tau)}(1+f_e).
$$

Prove the partition property before the weighted identity. Then map
one published tree bound to the chosen stability assumptions. {5} Passing to the logarithm of a
grand partition function requires a formal power-series argument or a domain of analytic
convergence. The finite Mayer identity alone does not justify that passage.

**SM-07. Convergence and the thermodynamic limit.** Separate the convergence of the low-activity
Mayer series from the general existence of a thermodynamic limit. State a stable, regular
interaction class, a consistent activity normalization, the admissible containers, and explicit
bounds. The hard-sphere-plus-patch model includes orientations, so verify the extension from any
theorem stated for position-only pair potentials. General Lennard-Jones stability is an additional
theorem before applying such results to a soft reference. {4,5}

For example, with the normalization in SM-03, a canonical target for admissible growing
cubes $\Lambda_n$ and $N_n/|\Lambda_n|\to\rho>0$ is a finite sequence-independent limit

$$
a(T,\rho)=\lim_{n\to\infty}\frac{-\log Z_{N_n}(\Lambda_n,T)}{N_n}.
$$

The first analytic milestone is a published convergence bound with every constant and assumption
represented in Lean. The longer milestone is a precise thermodynamic-limit theorem and the
conditions needed for derivatives of that limit. Both are **known results** to select and
formalize. A low-activity convergence result has a restricted domain, while dense-liquid
coexistence requires additional arguments.

**WT-02. From bond graphs to the TPT1 closure.** Choose one exact microscopic model and trace
the published association derivation. Record separately the reference correlations, single-site
bonding, exclusion of multiple bonds for a pair where required, treatment of rings, and any
factorization of correlations between bonds. Establish the combinatorial or variational
identities that are exact under their stated assumptions, then explicitly identify the closure
leading to mass action and the displayed association free energy. {2,3}

A convergent Mayer expansion for the underlying pair model does not by itself justify the TPT1
resummation. Proving uniqueness of the resulting site fractions likewise addresses the adopted
equations. The relation of the closure to the microscopic Gibbs distribution remains a separate
theorem or approximation claim.

## Key questions and conjectures

**Which statements should we aim to express in Lean?** The three targets below have different
mathematical status. A precise statement is a useful milestone even before its proof is feasible.

| Target | Mathematics needed to state it | First result that could change the plan |
| --- | --- | --- |
| SM-07, a thermodynamic limit for a chosen patch fluid | Measurable positions and orientations, hard-core constraints, stable interactions, a sequence of growing containers and a common density limit | Verify the hypotheses of an existing limit theorem or exhibit a missing hypothesis. This is a literature formalization task. |
| RS-01, a quantitative error for association | Two consistently normalized free energies, connected cluster integrals, inverse activity series and differentiability on a specified domain | Compute the first differing virial coefficient. A mismatch can refute a proposed error order. This is the central research question. |
| RS-02, sensitivity of coexistence | Differentiable branch maps, common units, a norm and quantitative lower bounds on slopes or inverse Jacobians | Prove a conditional error bound on isolated branches. This uses established analysis. Its applicability depends on the EOS estimates. |

**RS-01. A testable conjecture for a specified microscopic model.** Start with SM-02 in three
dimensions. As a candidate, take diameter $d$, two antipodal patches $A,B$ with angular
half-width $\pi/12$ and unlike bonds of depth $\epsilon>0$ for $d\le R<1.05d$ when both
patches face the line of centers. Use normalized uniform orientations, zero energy otherwise
outside the core, and allow rings. First check that the geometry enforces the bonding restrictions.
Two neighbors in one cone would be at distance at most
$0.05d+2(1.05d)\sin(\pi/12)<d$, violating the hard core.

Compare the exact residual free energy with **exact hard-sphere reference plus TPT1**, using
the exact hard-sphere pair correlation in WT-01. This deliberately isolates closure error from
empirical fits. Use the same density and temperature for both descriptions. Write
$u=\rho d^3$ and $e=a^r_{exact}-a^r_{TPT1}$. For $1\le\beta\epsilon\le2$, can we
exhibit explicit $u_0>0$ and finite constants $C_0,C_1$ such that

$$
0<u\le u_0\quad\Longrightarrow\quad
|e|\le C_0u^2,\qquad |\partial_u e|\le C_1u \ ?
$$

This is a **candidate conjecture** for review. The interval and geometry are proposed test
conditions. No novelty, optimal order or useful numerical range is established. The first
falsification test uses the virial expansion at fixed temperature.

$$
Z=1+B_2\rho+B_3\rho^2+\cdots,\qquad
a^r=B_2\rho+\tfrac12 B_3\rho^2+\cdots .
$$

In the symmetric case $K=\rho\Delta(\rho)$, WT-01 gives
$\partial_\rho a^{assoc}(0)=-\Delta(0)$. Check whether
$B_2^{exact}=B_2^{HS}-\Delta(0)$ by integrating both directed patch choices with the
factor $1/2$ in SM-05. A mismatch rules out the stated quadratic bound. If they agree,
compare the third coefficients and bound both remaining series and their differentiated
tails. Agreement at finitely many orders alone cannot produce explicit constants.
Separate low-activity convergence, inversion to density, control of the reference correlations
and any reorganization of the graph series. A counterexample or a substantially narrower
domain would also be useful. Double-bond extensions {8} illustrate the importance of the
diagram class. Audit the literature before making a research claim.

**RS-02. What would an EOS error imply for saturation?** Take two pure-fluid EOSs at the
same $T$ with consistently normalized chemical potentials on common isolated vapor and
liquid branches over a pressure interval $J$. Define $H(p)=\mu_V(p)-\mu_L(p)$ and
$\tilde H$ analogously, evaluated at each model's own pressure roots. Assume both have
zeros in $J$ and differentiable branches with positive densities. For the first model,

$$
H'(p)=\frac{1}{\rho_V(p)}-\frac{1}{\rho_L(p)}\ge b>0,\qquad
\sup_{p\in J}|H(p)-\tilde H(p)|\le\delta
\quad\Longrightarrow\quad |p_{sat}-\tilde p_{sat}|\le\delta/b .
$$

The derivative follows from $d\mu=dp/\rho$ along an isotherm. Apply the mean value theorem
between the zeros. For branch $j$, suppose both densities lie in the same window,
$p_{j,\rho}\ge b_j>0$ throughout it and the two pressure functions differ by at most
$\delta_j$ there. Then

$$
|\rho_j(p_{sat})-\tilde\rho_j(\tilde p_{sat})|
\le(\delta_j+\delta/b)/b_j .
$$

Prove the branch hypotheses and the gap estimate independently. AP-01 controls errors at
a common state, so moving to different roots costs a further density or potential estimate.
As phases coalesce the lower bound on the volume gap can vanish. RS-01 concerns dilute
states and supplies no dense-liquid estimate. Global phase selection adds VLE-03.

**DFT-01. Connection to spatial fluids.** After SM-01, first prove a finite ideal-gas wall example
on accessible cells with equilibrium populations $n_j^\star>0$ and trial populations
$n_j\ge0$. Exclude forbidden cells or require zero population there. In the same temperature
and external field, the ideal grand-potential gap takes the form

$$
\beta(\Omega[n]-\Omega[n^\star])=
\sum_j\left[n_j\log(n_j/n_j^\star)-n_j+n_j^\star\right]\ge0 .
$$

Use the limit at zero. The linear terms matter because the total populations can differ.
Then map the
constrained-search definition of the exact interacting intrinsic functional and its
representability conditions. {6,7} An approximate SAFT-based functional needs separate
justification for its spatial closure and pair correlations. This branch gives a later
application of the same probability and free-energy foundation.

## Term-combination rules supported by the foundation

For each term, record its reference measure, molecular and segment density conventions, interaction
contributions already counted, required reference correlations, domain, and derivation assumptions.
A composite hard-chain reference can contain hard-sphere and chain contributions. Combining it
with another term requires checking those contributions for overlap and checking that the needed
contact correlations refer to the chosen model.

Treat a published recipe, a candidate with additional hypotheses, and a combination with a
demonstrated conflict as different outcomes of the scientific map. Keep this assembly question
distinct from the mixing rules that define unlike-species parameters. A candidate's mathematical
well-formedness, approximation justification, and agreement with simulation or experiment are
separate claims to record.

## Proposed implementation order and review

Start with TH-02 and EOS-01 for the derivative convention, WT-01 for association, and SM-01
and SM-04 for the statistical foundations. In parallel, discuss AP-02 with Physlib. The first
mixture milestone is MIX-01 and the binary TH-02 identities, followed by a validated VLE-01
box for the 320 K example. Items 1 and 2 of TH-03 come before those binary identities, which
differentiate in the amounts. Whether TH-03 is built here first or contributed to Physlib first
is undecided. Defer global mixture stability until its competitor set is explicit. Next
develop SM-02, SM-03, SM-05 and PT-01, then the analytic and resummation work in SM-06, SM-07 and WT-02.
WT-01 can reuse the symmetric two-site proof from the external review implementation after its
definitions have been matched to this repository.
Use the external ethanol review certificate as evidence that numerical proposals can be checked
for an encoded equation of state. Its exact-real guarantees remain scoped to that encoded
approximation and its certified state windows.

Each implementation item should name its mathematical statement, source theorem or equation,
dependencies, domain, and acceptance test. Review the meaning of definitions and assumptions as
well as the proof. For an inference pilot, record attempted tasks, accepted results, failed
attempts, inference use, and expert review time. Count literature formalization and any newly
established research result separately.

## Lean References

1. [Physlib canonical ensemble map](https://github.com/leanprover-community/physlib/blob/4e2182f2b6f0a54207a2fa62002c264217f875d6/Physlib/StatisticalMechanics/CanonicalEnsemble/API-map.md),
   particularly CanonicalEnsemble.helmholtzFreeEnergy and the finite-ensemble results.
2. [Mathlib relative entropy](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/InformationTheory/KullbackLeibler/Basic.lean),
   including integral_llr_add_sub_measure_univ_nonneg and klDiv_eq_zero_iff.
3. [Mathlib finite graph definitions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Basic.lean).
   These definitions supply graph objects. The weighted identities above remain proposed tasks.
4. [Physlib two-state canonical ensemble](https://github.com/leanprover-community/physlib/blob/4e2182f2b6f0a54207a2fa62002c264217f875d6/Physlib/StatisticalMechanics/CanonicalEnsemble/TwoState.lean),
   especially `twoState_partitionFunction_apply_eq_cosh`.
5. [Mathlib Taylor estimates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/Taylor.lean),
   including `taylor_mean_remainder_lagrange` and `exists_taylor_mean_remainder_bound`.
6. [Mathlib symmetric second derivative](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean),
   particularly `ContDiffAt.isSymmSndFDerivAt`.
7. [Physlib curried derivatives](https://github.com/leanprover-community/physlib/blob/4e2182f2b6f0a54207a2fa62002c264217f875d6/Physlib/Mathematics/ForMathlib/FDerivCurry.lean),
   including `fderiv_swap` and the `fderiv_uncurry_differentiable_fst` family.
8. [Physlib partial derivatives on products](https://github.com/leanprover-community/physlib/blob/4e2182f2b6f0a54207a2fa62002c264217f875d6/Physlib/Mathematics/Calculus/PartialDerivatives.lean),
   including `fderiv_apply_zero_prod` and `deriv_fderiv_apply_comm`.
9. [Mathlib bivariate implicit function](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ImplicitFunction/Bivariate.lean),
   particularly `implicitFunctionOfBivariate`.

## References

1. [Canonical ensemble API map](https://github.com/leanprover-community/physlib/blob/4e2182f2b6f0a54207a2fa62002c264217f875d6/Physlib/StatisticalMechanics/CanonicalEnsemble/API-map.md).
2. W. G. Chapman, K. E. Gubbins, G. Jackson and M. Radosz,
   [New reference equation of state for associating liquids](https://doi.org/10.1021/ie00104a021),
   Ind. Eng. Chem. Res. 29 (1990) 1709–1721.
   M. S. Wertheim, [Fluids with highly directional attractive forces. I. Statistical thermodynamics](https://doi.org/10.1007/BF01017362)
   and [II. Thermodynamic perturbation theory and integral equations](https://doi.org/10.1007/BF01017363),
   J. Stat. Phys. 35 (1984) 19–34 and 35–47.
3. S. Dufal et al.,
   [The A in SAFT](https://doi.org/10.1080/00268976.2015.1029027),
   Mol. Phys. 113 (2015) 948–984, with its
   [corrigendum](https://doi.org/10.1080/00268976.2017.1402604).
   The reference-fluid and association approximations in a
   specific implementation must be matched to their actual source equations.
4. D. Ruelle, Statistical Mechanics. Rigorous Results (1969), particularly the thermodynamic-limit
   construction. For an ensemble-specific analysis, see M. K.-H. Kiessling,
   [On Ruelle's construction of the thermodynamic limit for the classical microcanonical entropy](https://arxiv.org/abs/0810.2084).
5. A. Procacci and S. A. Yuhjtman,
   [Convergence of Mayer and Virial expansions and the Penrose tree-graph identity](https://arxiv.org/abs/1508.07379),
   Lett. Math. Phys. 107 (2017) 31–46. This is a source for exact graph identities and
   convergence bounds for a specified stable, tempered pair-potential class.
6. W. S. B. Dwandaru and M. Schmidt,
   [Variational principle of classical density functional theory via Levy's constrained search method](https://arxiv.org/abs/1104.3951),
   Phys. Rev. E 83 (2011) 061133.
7. M. Jex, M. Lewin and P. S. Madsen,
   [Classical Density Functional Theory. Representability and Universal Bounds](https://arxiv.org/abs/2210.07785),
   J. Stat. Phys. 190 (2023) 73.
8. M. P. Howard, Z. M. Sherman, D. J. Milliron and T. M. Truskett,
   [Wertheim's thermodynamic perturbation theory with double-bond association and its application to colloid-linker mixtures](https://arxiv.org/abs/2010.08027).
   J. Chem. Phys. 154 (2021) 024905.
   Verify the selected extension and diagram assumptions in the primary text before using it
   as a reference for a new approximation bound.
9. J. A. Barker and D. Henderson,
   [Perturbation Theory and Equation of State for Fluids. II. A Successful Theory of Liquids](https://doi.org/10.1063/1.1701689),
   J. Chem. Phys. 47 (1967) 4714–4721.
10. N. F. Carnahan and K. E. Starling,
    [Equation of State for Nonattracting Rigid Spheres](https://doi.org/10.1063/1.1672048) (1969).
11. [Thermodynamic Characterization of Gas Mixtures for Non-Thermal Plasma CO₂ Conversion Applications with Soft-SAFT](https://doi.org/10.1021/acs.jced.3c00131),
    Eqs. 2–3 for the unlike diameter and energy factors.
12. J. K. Johnson, J. A. Zollweg and K. E. Gubbins,
    [The Lennard-Jones equation of state revisited](https://doi.org/10.1080/00268979300100411) (1993).
    For the numerical coefficient convention see the review implementation of
    [JZG](https://github.com/ismailalkhatib44-del/LeanSAFT-ethanol-review/blob/codex/ethanol-review/LeanSAFT/Evaluation.lean).
13. J. K. Johnson, E. A. Müller and K. E. Gubbins,
    [Equation of State for Lennard-Jones Chains](https://doi.org/10.1021/j100076a028) (1994).
    The [encoded contact table](https://github.com/ismailalkhatib44-del/LeanSAFT-ethanol-review/blob/codex/ethanol-review/LeanSAFT/ChainEvaluation.lean)
    uses inverse-temperature powers starting at zero.
14. C. G. Albà, L. F. Vega and F. Llovell,
    [A consistent thermodynamic molecular model of n-hydrofluoroolefins and blends for refrigeration applications](https://doi.org/10.1016/j.ijrefrig.2020.01.008), Eq. 4.
15. J. C. Pàmies, [doctoral thesis](https://tesisenred.net/bitstream/handle/10803/8522/thesis_Josep_Pamies.pdf?isAllowed=y&sequence=1),
    Tables 4.1 and 4.10 for the parameter sets used here.
16. M. L. Michelsen,
    [The isothermal flash problem. Part I. Stability](https://doi.org/10.1016/0378-3812(82)85001-2) (1982).
17. R. Span, E. W. Lemmon, R. T Jacobsen, W. Wagner and A. Yokozeki,
    [A Reference Equation of State for the Thermodynamic Properties of Nitrogen for Temperatures from 63.151 to 1000 K and Pressures to 2200 MPa](https://doi.org/10.1063/1.1349047),
    J. Phys. Chem. Ref. Data 29 (2000) 1361–1433. Sec. 4.3, Eqs. 56–78 for the property relations.
18. E. W. Lemmon, R. T Jacobsen, S. G. Penoncello and D. G. Friend,
    [Thermodynamic Properties of Air and Mixtures of Nitrogen, Argon, and Oxygen From 60 to 2000 K at Pressures to 2000 MPa](https://doi.org/10.1063/1.1285884),
    J. Phys. Chem. Ref. Data 29 (2000) 331–385. Sec. 4.7, Eqs. 27–47 for the same relations.
