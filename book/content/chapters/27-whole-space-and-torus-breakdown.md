---
number: 27
slug: whole-space-and-torus-breakdown
title: Whole-space and torus breakdown
summary: The local field is cut off in space and time, its residual is continued through t = 1 by a Borel extension, and an energy estimate plus a uniqueness argument without pressure growth conditions turn the local blowup into Theorem 1.1. A parabolic compression and periodization give the torus statement. The chapter ends with the Lean chain from the local field to the two comparator theorems.
phases: [ns-breakdown]
---

::: plain
Chapter 26 produced a flow, before the blowup time, whose error in the equation vanishes to every order at the singular point. To turn it into the theorem I cut it off so it is compactly supported and at rest at the start. Then I call its error the force and extend that force smoothly past the blowup time. I show the energy stays bounded, and that any smooth finite-energy solution with this force must be the constructed flow, so none exists past the blowup. A rescaling handles every viscosity, and copies of a shrunken flow in every cell give the torus.
:::

Theorem 3.1 gives a local field $u_{\mathrm{loc}}=\operatorname{curl}A+\mathcal Be_\theta$, $p_{\mathrm{loc}}$ on $\Omega_*=\{\tau>0,\ q<q_*\}$ whose residual vanishes to infinite order at the singular point $(0,1)$, whose exterior is an exact {{c27.heatswirl}}, and whose swirl grows like $\tau^{-A}$. It does not yet give an {{c27.admissible}}. The residual is defined only for $t<1$, the fields are not compactly supported, and nothing is at rest at $t=0$. The force is defined as the residual of the cut flow, so the work is to show it is allowed. Proposition 10.1 gives compact support, Lemma 10.3 smoothness through $t=1$, Lemma 10.4 bounded energy and Lemma 10.5 uniqueness. Together they give Theorem 1.1, [[NavierStokesR3.theorem_1_1]], and Corollary 10.6 on the torus, which the Comparator theorems export and [Chapter 33](#/chapter/reading-the-lean-proof) builds. I work at viscosity one until 10.4.

## 10.1 Localization within the local domain

::: plain
I multiply the local flow by a smooth cutoff in space and time, so it vanishes far away and at early times and is untouched near the singular point. The cutoff acts on the vector potential and the velocity is taken as the curl afterwards. A curl always has zero divergence, so the cut field is divergence-free automatically, at the price of an extra term where the cutoff varies.
:::

### Why the potential can be cut

The localization multiplies $A$, $\mathcal B$ and $p_{\mathrm{loc}}$ by a cutoff and only then takes the curl. For that, $A$ must be smooth at the axis and vanish in the heat exterior. The zero in the exterior matters later: there the cut velocity has no extra term, so the only cutoff effects near the terminal time come from the swirl and the pressure, which have explicit formulas.

::: details Proof that the potential is smooth and vanishes outside

The base potential comes from the {{c27.stream}}

$$
S_n=q^{1-A+2nh}\int_0^XU_n(X',\eta)\,dX',\qquad S=S_0+\sum_{n\ge1}\chi(c_nq)S_n,\qquad A_{\mathrm{base}}=\frac{S}{r}e_\theta .
\tag{10.1}
$$

Each $S_n$ is the running integral in the similarity variable $X$ of the $n$-th axial velocity coefficient. The cutoffs $\chi(c_nq)$ are the summation cutoffs of Proposition 5.5.

Every axial coefficient has zero total moment, $\int_0^\infty U_n\,dX=0$, by (4.28) and (5.10). So each $S_n$ vanishes beyond the common support of the $U_n$: once the disc of radius $X$ contains all of the profile, the net axial flux through it is zero. Near the axis $S=r^2a(r^2,z,t)$ with $a$ smooth, and $(S/r)e_\theta=a(r^2,z,t)(-x_2,x_1,0)$ is smooth in Cartesian coordinates. The wave potentials are supported in the annulus. The mean potential $\Psi=r^{-1}I_c(r\gamma_{d,\mathrm{phys}})$ vanishes beyond the source, because $I_c=I-\chi_mJ$ and $I=J$ there. Hence $A=0$ for $X\ge X_{\mathrm{ext}}$.

:::

### Proposition 10.1

There are a compact $K\subset\mathbb R^3$ and smooth $(u,p)$ on $\mathbb R^3\times[0,1)$, supported in $K$ at every time, with

$$
\operatorname{div}u=0,\qquad u(\cdot,t)=p(\cdot,t)=0\ \text{for all sufficiently small }t\ge0,
\tag{10.2}
$$

that agree with $(u_{\mathrm{loc}},p_{\mathrm{loc}})$ near the origin for $t$ close to $1$.

The rest condition in (10.2) is stronger than a zero initial datum: the fields vanish on a whole interval of time after $t=0$. It makes the zero extension to negative times smooth, and it lets the torus construction shift the time origin without creating a kink. Near the singular point the force is the original residual, which is flat there. Away from it the force is made of cutoff terms built from fields that stay smooth up to the terminal time.

::: details Keeping the cutoff inside the local domain

The paper needs the cutoff support to stay inside $\Omega_*$, so it first bounds $q$ in terms of $z$ and $\tau$. From the coordinates (3.2): if $1-\eta^2\ge1/2$ then $q\le2\tau$, and otherwise $|\eta|>2^{-1/2}$ and $q\le(\sqrt2|z|)^{1/D}$. So

$$
q\le C_0\bigl(\tau+|z|^{1/D}\bigr).
\tag{10.3}
$$

The bound is uniform in $r$, which is what lets a cylinder $\{r<r_0,|z|<z_0\}$ of any radius fit inside $\Omega_*$ at late times: the constraint $q<q_*$ is controlled by the height $z_0$ and the time window $\tau_0$ alone.

:::

Choose $\tau_0<1/2$ and $z_0$ with $C_0(\tau_0+z_0^{1/D})<q_*/2$, an axisymmetric $\chi_x$ equal to one on $\{r\le r_0/2,|z|\le z_0/2\}$ and supported in $\{r<r_0,|z|<z_0\}$, and $\chi_t(t)$ equal to $0$ for $1-t\ge\tau_0$ and $1$ for $1-t\le\tau_0/2$. With $c=\chi_x\chi_t$,

$$
u=\operatorname{curl}(cA)+c\mathcal Be_\theta,\qquad p=c\,p_{\mathrm{loc}} .
\tag{10.4}
$$

By (10.3), every point of the support of $c$ has $q<q_*/2$, so the cutoff support stays a fixed distance away from the outer boundary $q=q_*$ of the local domain, and the zero extension outside it is smooth. The swirl part $c\mathcal Be_\theta$ can be cut directly because an axisymmetric azimuthal field has zero divergence whatever its profile.

The product rule gives $u=cu_{\mathrm{loc}}+\nabla c\times A$, and $\operatorname{div}u=\operatorname{div}\operatorname{curl}(cA)+r^{-1}\partial_\theta(c\mathcal B)=0$. The force on $[0,1)$ is defined as the residual,

$$
f=\mathcal R(u,p)=\partial_tu+(u\cdot\nabla)u-\Delta u+\nabla p,
\tag{10.5}
$$

cutoff derivatives included. Its divergence need not vanish, and $p$ solves $-\Delta p=\sum\partial_i\partial_j(u_iu_j)-\operatorname{div}f$. The problem statement places no condition on the divergence of the force, so a force with a gradient part is allowed.

### The Lean cutoffs

The Lean construction uses fixed cutoffs. [[NavierStokes.SpatialLocalization.spatialCutoff]] is $\chi(16r^2)\chi(4z)$, built from [[NavierStokes.SmoothCutoffs.cutoff]]. It equals one on $r^2<1/32$, $|z|<1/8$ and vanishes off [[NavierStokes.SpatialLocalization.supportCylinder]], the closed cylinder $r^2\le1/16$, $|z|\le1/4$. The time cutoff is [[NavierStokes.SmoothCutoffs.timeSwitch]] $=1-\chi(4t/3)$, which is zero for $|t|\le3/8$ and one for $t\ge3/4$. The Lean local fields are smooth on all of $t<1$ ([Chapter 26](#/chapter/closing-the-iteration)), so the cutoffs need no further parameters.

::: details The Lean declarations

[[NavierStokes.TimeLocalization.activatedVelocity]] and [[NavierStokes.TimeLocalization.activatedPressure]] multiply by the time switch, and [[NavierStokes.SpatialLocalization.periodicPressure]] is the cut pressure. The local theorem [[NavierStokes.LocalPaper.local_theorem]] and the compact candidate [[NavierStokes.R3CompactCandidate.selected_compact_candidate]] are both built from the stages at the selected budget of Chapter 26. Lean does not state the agreement of the two sets of fields near the origin as a separate theorem.

The Lean cutoff is a Mathlib `ContDiffBump` with inner radius $1/2$ and outer radius $1$, so $\chi(s)=1$ for $|s|\le1/2$ and $\chi(s)=0$ for $|s|\ge1$. Then $\chi(16r^2)=1$ exactly when $16r^2\le1/2$, that is $r^2\le1/32$, and it vanishes once $16r^2\ge1$, that is $r^2\ge1/16$. The other radii follow in the same way.

:::

![Left, the spatial cutoff in the r z half plane, dark on a plateau and fading to zero inside a drawn support cylinder. Right, the time switch rising smoothly from zero at t = 3/8 to one at t = 3/4.](assets/ch27-localization.png "The Lean localization. (a) `spatialCutoff` $=\chi(16r^2)\chi(4z)$ on the $(r,z)$ half plane. It is one on the dashed plateau $r^2<1/32$, $|z|<1/8$ and vanishes outside the support cylinder $r^2\le1/16$, $|z|\le1/4$. (b) `timeSwitch` $=1-\chi(4t/3)$. The fields vanish for $t\le3/8$ and equal the local fields for $t\ge3/4$.")

The band between the dashed plateau and the solid cylinder is the only place where $\nabla c\neq0$, so every cutoff term in the force lives there, a fixed distance from the singular point. Near $t=1$ the time switch is identically one and contributes no terms.

## 10.2 Limits of force derivatives at the terminal time

::: plain
An admissible force must be smooth through the blowup time, but the force I have is only defined before it. I show that every derivative of the force has a limit as time approaches one, then build a smooth continuation past that time whose derivatives match those limits. The limits exist because the force is the part of the equation the velocity fails to satisfy, and near the singular point it fails by less than any power of the distance.
:::

### Lemma 10.2

For every $\alpha$ and $j$, $\partial_x^\alpha\partial_t^jf$ converges uniformly on $\mathbb R^3$ as $t\uparrow1$. There are $F_j\in C_c^\infty(\mathbb R^3;\mathbb R^3)$ supported in $K$ with

$$
\lim_{t\uparrow1}\partial_x^\alpha\partial_t^jf(x,t)=\partial_x^\alpha F_j(x),\qquad \partial_x^\alpha F_j(0)=0 .
\tag{10.6}
$$

The second equation is the flatness of the residual surviving the passage to $t=1$. The proof treats three pieces of the terminal slice: where $q$ is bounded below, the explicit heat swirl in the plane of the singular point, and the singular point itself, where flatness does the work.

::: details Proof of Lemma 10.2

The terminal slice $\{t=1\}$ minus the origin is covered by two regions.

*Where $q$ is bounded below.* Theorem 3.1(ii) bounds every physical derivative of $A$, $\mathcal Be_\theta$, $p_{\mathrm{loc}}$ uniformly up to $\tau=0$ on compact sets with $q$ bounded below. The fundamental theorem of calculus gives

$$
\sup_{K_0}\bigl|\partial_x^\alpha\partial_t^jG(\cdot,t')-\partial_x^\alpha\partial_t^jG(\cdot,t)\bigr|\le|t'-t|\sup_{K_0\times[t,t']}|\partial_x^\alpha\partial_t^{j+1}G|,
$$

so each derivative is uniformly Cauchy. The cutoffs and the finite expression (10.5) keep this. Each derivative needs a bound on the next one, which Theorem 3.1(ii) supplies at every order.

*Where $r>0$ and $q$ is small.* There $X\ge X_{\mathrm{ext}}$ and the velocity is the {{c27.heatswirl}}

$$
K(r,\tau)=c_\infty s^{-A}H(2\tau/s),\qquad s=r^2/2 .
\tag{10.7}
$$

Differentiating the integral (A.32) for $H$ under a majorant $Ce^{-v}v^{h+j}$ gives

$$
|\partial_\tau^jK(r,\tau)|\le C_jr^{-1-2h-2j},\qquad \Bigl|\partial_\tau^j\frac{K(\rho,\tau)^2}{\rho}\Bigr|\le C_j\rho^{-3-4h-2j}.
\tag{10.8}
$$

Neither bound depends on $\tau$, so at a fixed positive radius the heat swirl and all its time derivatives stay bounded up to $\tau=0$.

The second majorant is integrable on $\rho\ge r_->0$, so $\partial_\tau^jp_{\mathrm{loc}}=-\int_r^\infty\partial_\tau^j(K^2/\rho)\,d\rho$ has a uniform one-sided limit. Here $A=0$, and the uncut residual is zero by the heat equation and $\partial_rp_{\mathrm{loc}}=K^2/r$. So the force in this region consists only of terms with a derivative on a cutoff, each a product of a fixed smooth cutoff with $K$, $p_{\mathrm{loc}}$ or their derivatives, all of which have limits.

If $z\neq0$ then $q\ge|z|^{1/D}>0$, and if $z=0$, $x\ne0$ then $r>0$, so the two regions cover the slice away from the origin. Near the origin the cutoffs are one and the flatness (3.4) gives

$$
|\partial_x^\alpha\partial_t^jf(x,t)|\le C_{\alpha,j,N}\bigl(\tau+|z|^{1/D}\bigr)^N .
\tag{10.9}
$$

For a tolerance, first pick a small ball where (10.9) is below it, then a late time for the finitely many patches covering the rest of $K$. The limits vanish at the origin. Integrating along spatial segments and in time identifies the limits and gives

$$
\partial_x^\alpha\partial_t^jf(x,t)=\partial_x^\alpha F_j(x)-\int_t^1\partial_x^\alpha\partial_t^{j+1}f(x,s)\,ds .
\tag{10.10}
$$

:::

![Left, on log axes, the swirl on the growth path rising like tau to the minus A while a heuristic core energy falls. Right, the exterior swirl divided by its terminal profile, plotted against r for two values of tau, approaching one.](assets/ch27-terminal-limits.png "What has a limit at $t=1$ and what does not, with $h=1/200$. (a) The swirl on the growth path $\tau^{-A}$, $A=1/2+h$, against the heuristic core energy $\tau^{-2A}\cdot\tau\cdot\tau^{1/2-h}=\tau^{1/2-3h}$. The markers sit at $\tau=4.9\times10^{-4}$. (b) The exterior swirl (10.7) divided by its terminal value $c_\infty s^{-A}$, which equals $H(2\tau/s)$, for two values of $\tau$. At each fixed $r>0$ it tends to $H(0)=1$, and the vertical line marks $r=\sqrt{2\tau}$.")

Panel (a) is why the energy can stay bounded while the speed does not: at $\tau=4.9\times10^{-4}$ the swirl factor is $\tau^{-A}\approx46.9$ while the heuristic core energy is $\tau^{1/2-3h}\approx0.025$. The exponent $1/2-3h=0.485$ is positive because $h<1/6$.

![Animation of the terminal limits as tau decreases, with the markers moving along the growth and energy lines and the exterior ratio curve rising toward one.](assets/ch27-terminal-limits.gif "Animation of Figure 27.2. Sixty frames with $\tau$ decreasing geometrically. The ratio curve converges to one from the right, while the speed on the growth path diverges.")

### Worked example: the exterior ratio

The heat swirl approaches its terminal profile quickly at a fixed distance from the axis and slowly close to it, which is why the proof of Lemma 10.2 cuts out a small ball and uses flatness inside it. With $h=1/200$, at $\tau=4.9\times10^{-4}$ the point $r=\sqrt{2\tau}\approx0.031$ has $s=\tau$ and $2\tau/s=2$, so the ratio there is $H(2)=0.99538$. At the same $\tau$ and $r=10^{-3}$, $2\tau/s=1960$ and the ratio is $H(1960)=0.96555$.

### Lemma 10.3: a force through $t=1$

::: plain
{{c27.borel}} builds a smooth function with any prescribed list of Taylor coefficients by adding up the Taylor terms, each multiplied by a cutoff in time that switches off sooner for higher terms. The Taylor series may diverge, but the shrinking cutoffs make the sum converge without changing the derivatives at the matching time.
:::

The limits $F_j$ are {{c27.taylor}}. Pick $\chi_0\in C_c^\infty(\mathbb R)$, one near $0$ and zero on $[1,\infty)$, and for $\sigma=t-1\ge0$ set

$$
f(x,1+\sigma)=\sum_{j=0}^\infty\chi_0(b_j\sigma)\frac{\sigma^j}{j!}F_j(x).
\tag{10.11}
$$

The $j$-th term is the $j$-th Taylor term of the force at $t=1$, switched off once $\sigma\ge b_j^{-1}$. Since every $b_j\ge1$, every term vanishes for $\sigma\ge1$, that is for $t\ge2$, so the force is compactly supported in space-time.

::: details Why the series converges and matches the jets

On the support of the $j$-th summand $\sigma\le b_j^{-1}$. When $a$ derivatives fall on the cutoff they produce $b_j^a$ times a monomial of degree $j-m+a$, which is at most $b_j^{-(j-m+a)}$. So

$$
\Bigl\|\partial_x^\alpha\partial_\sigma^m\Bigl(\chi_0(b_j\sigma)\frac{\sigma^j}{j!}F_j\Bigr)\Bigr\|_\infty\le C_{j,m}\,b_j^{m-j}\,\|F_j\|_{C^{|\alpha|}} .
\tag{10.12}
$$

The product is $b_j^{m-j}$ whatever $a$ is. So as long as $m<j$, a larger $b_j$ makes the term smaller, and each fixed derivative of the tail can be made summable.

The paper takes $b_0=1$ and, for $j\ge1$, the least integer $b>b_{j-1}$ with $C_{j,m}b^{m-j}\|F_j\|_{C^a}\le2^{-j}$ for all $a+m\le\lfloor j/2\rfloor$. Then every fixed derivative of the tail converges uniformly. At $\sigma=0$ each cutoff is constant, so the $m$-th time derivative picks out $F_m$ alone, and (10.10) shows the jets match from both sides. Each summand vanishes for $\sigma\ge1$, so $f$ is supported in $K\times[0,2]$ and lies in $C_c^\infty(\mathbb R^3\times(0,\infty))$. The decay bounds of the problem statement follow from compact support: $|\partial_x^\alpha\partial_t^mf|\le M_{\alpha,m}(3+R)^k(1+|x|+t)^{-k}$ with $K\subset B(0,R)$, since $1+|x|+t\le3+R$ on the support.

:::

::: details The Lean declarations

[[NavierStokes.BorelExtension.term]] is $\chi(b s)\,s^j/j!\,v$. [[NavierStokes.BorelExtension.norm_iteratedDeriv_term_le]] is (10.12) in the form $\|\partial^k\mathrm{term}\|\le(b^k/b^j)\,\mathrm{templateBound}$. The scale is chosen by [[NavierStokes.BorelExtension.localScale]], an integer larger than $2^j$ times the sum of the template bounds over $k<j$, and then made doubling by [[NavierStokes.DiagonalScale.doublingEnvelope]]: $b_0=\max(1,\mathrm{loc}_0)$, $b_{n+1}=\max(\mathrm{loc}_{n+1},2b_n)$. [[NavierStokes.BorelExtension.term_derivative_tail_bound]] then gives the bound $2^{-j}$ for every $k<j$. [[NavierStokes.BorelExtension.extension_jets]] says the $k$-th derivative of [[NavierStokes.BorelExtension.extension]] at $0$ is $a_k$. The space-time force is [[NavierStokes.CandidateFromLimits.force]], glued by [[NavierStokes.SpacetimeGluing.smoothExtension]]. Its smoothness is [[NavierStokes.SpacetimeGluing.smoothExtension_contDiff]], and [[NavierStokes.CandidateFromLimits.force_eq_activated_residual]] says it equals the residual of the activated fields before time one. The two inputs of Lemma 10.2 are [[NavierStokes.JointResidualLimits.AwayExtensions]], a one-sided smooth extension at every terminal point $(1,x)$ with $x\neq0$, and [[NavierStokes.JointResidualLimits.VanishingJointJets]], which says all full jets tend to zero at $(1,0)$ from the past. Then [[NavierStokes.SpacetimeEndpoint.contDiffOn_joint_extension]] and [[NavierStokes.SpacetimeEndpoint.boundary_jets_eq_limits]] identify the jets at $t=1$. The doubling envelope keeps the scales strictly increasing, so the paper's condition $b>b_{j-1}$ never has to be checked separately.

:::

### Worked example: the first Borel scales

[Figure 27.4](#/chapter/whole-space-and-torus-breakdown/figure-ch27-borel-extension) runs the Lean recipe on the model jets $a_j=(j!)^2$, for which the Taylor series diverges at every nonzero time, with the Leibniz template bound

$$
\mathrm{templateBound}_{j,k}=a_j\sum_{i\le k}\binom ki\frac{S_i}{(j-k+i)!},\qquad S_i=\sup|\chi_0^{(i)}| ,
$$

where for the Mathlib bump used here $S_0=1$, $S_1\approx4$, $S_2\approx39.4$, $S_3\approx885$. This is the product rule on the unit scale. At $j=2$, $a_2=4$. For $k=0$ the bound is $4\cdot S_0/2!=2$. For $k=1$ it is $4(S_0/1!+S_1/2!)=4(1+2)=12$. The sum is $14$, and $2^2\cdot14=56$, so $\mathrm{loc}_2=57$ and $b_2=\max(57,6)=57$.

The sequence continues $3714$, $621011$, $237449620$, and $\log_{10}b_{10}=25.25$. For every $k<j$ the bound $b_j^{k-j}\mathrm{templateBound}_{j,k}$ is then below $2^{-j}$, because $b_j^{k-j}\le b_j^{-1}$ and $b_j>2^j\sum_{k<j}\mathrm{templateBound}_{j,k}$.

![Left, log10 of the derivative bounds of the j-th Borel term for k = 0 to 3, all falling far below the dashed line 2 to the minus j. Right, log10 of the local scales and of the doubling envelope b_j, which coincide.](assets/ch27-borel-extension.png "The Borel scales, computed from the Lean definitions with model jets $a_j=(j!)^2$ and a Leibniz template bound. (a) $\log_{10}$ of $b_j^{k-j}\,\mathrm{templateBound}_{j,k}$, the right side of (10.12), for $k=0,\dots,3$, against $2^{-j}$. (b) $\log_{10}$ of `localScale` $j$ and of the doubling envelope $b_j$. Here the local scales grow faster than doubling, so the envelope equals them.")

Each curve in panel (a) sits closest to the dashed line $2^{-j}$ at $j=k+1$ and then falls away steeply. In panel (b) $\log_{10}b_j$ grows faster than linearly, which is the superexponential growth the divergent model series forces.

## 10.3 Energy and comparison

::: plain
The kinetic energy stays bounded even though the maximum speed blows up, because the fast flow fills a region that shrinks quickly. Any smooth solution with the same force, starting from rest and with bounded energy, must coincide with the constructed one before the blowup time, so it inherits the blowup.
:::

### Lemma 10.4

The Clay problem asks for bounded energy, so the constructed flow has to be a finite-energy solution up to its breakdown. With $\mathcal F(t)=\int_0^t\|f(s)\|_2\,ds$, $\mathcal F(1)<\infty$ and

$$
\|u(t)\|_2^2+2\int_0^t\|\nabla u(s)\|_2^2\,ds\le\mathcal F(t)^2\qquad(0\le t<1).
\tag{10.13}
$$

Starting from rest, all the energy present at time $t$ was put in by the force, and the most it can add is its accumulated $L^2$ size.

::: details Proof of Lemma 10.4

On $[0,T]$, $T<1$, the fields are smooth with fixed compact support, so pairing with $u$ gives

$$
\tfrac12\tfrac{d}{dt}\|u\|_2^2+\|\nabla u\|_2^2=\langle f,u\rangle .
\tag{10.14}
$$

The transport and pressure terms drop out: $\langle(u\cdot\nabla)u,u\rangle=\frac12\int u\cdot\nabla|u|^2=0$ and $\langle\nabla p,u\rangle=0$, both by integration by parts and $\operatorname{div}u=0$, with no boundary terms because everything has compact support.

Divide by $(\|u\|_2^2+\delta^2)^{1/2}$, drop dissipation, use Cauchy-Schwarz, integrate from the zero datum and let $\delta\downarrow0$: $\|u(t)\|_2\le\mathcal F(t)$. The $\delta$ is there because $\|u\|_2$ is not differentiable where it vanishes, and it vanishes on the whole rest interval. Returning to (10.14) with $\langle f,u\rangle\le\|f\|_2\mathcal F=\mathcal F'\mathcal F$, $\|u(t)\|^2_2+2\int_0^t\|\nabla u\|_2^2\le2\int_0^t\mathcal F'\mathcal F=\mathcal F(t)^2$. The energy stays bounded while $\|u\|_\infty\to\infty$, which panel (a) of [Figure 27.2](#/chapter/whole-space-and-torus-breakdown/figure-ch27-terminal-limits) illustrates.

:::

::: details The Lean declarations

In Lean this is [[NavierStokesR3.CompactEnergy.candidate_energy_estimates]], stated with $2\nu$ at general viscosity. [[NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le]] is the dissipation bound and [[NavierStokesR3.CompactEnergy.uniform_finite_energy]] the uniform energy bound used as a field of the candidate.

:::

### Lemma 10.5

Fix $T<1$. If $(v,P)$ is a smooth solution on $\mathbb R^3\times[0,T]$ with force $f$, zero datum and $v\in L^\infty([0,T];L^2)$, then $v=u$. No growth condition is placed on $P$ or on derivatives of $v$ at infinity.

The weak hypotheses match the Clay problem statement, which asks only for smoothness and bounded energy. A uniqueness theorem that needed decay of the pressure would leave open a competitor with a pressure growing at infinity, and the breakdown claim would not follow. The proof first identifies the competitor's pressure gradient with the singular-integral formula, since the difference is harmonic and lies in a negative Sobolev space. Then it bounds the energy of the difference inside a large ball by a constant over the radius and lets the ball grow.

::: details Proof of Lemma 10.5

Set $w=v-u$, $\pi=P-p$, $g_{ij}=v_iv_j-u_iu_j=w_iw_j+w_iu_j+u_iw_j$. The force cancels:

$$
\partial_tw+(v\cdot\nabla)w+(w\cdot\nabla)u=\Delta w-\nabla\pi,\qquad\operatorname{div}w=0 .
\tag{10.15}
$$

*Pressure gradient.* Define $\pi_*=\sum_{i,j}R_iR_jg_{ij}$ with {{c27.riesz}} $R_i$. $\|g(t)\|_1$ is bounded, so $\hat g$ is bounded and $\pi_*\in H^{-s}$ for $s>3/2$. For $a\in C_c^\infty(0,T)$, $H_a=\int a(\nabla\pi-\nabla\pi_*)dt$ lies in $H^{-3}$ and is harmonic, since $\Delta\pi=-\sum\partial_i\partial_jg_{ij}=\Delta\pi_*$. A harmonic tempered distribution in $H^{-3}$ has Fourier transform supported at $\{0\}$ and in a weighted $L^2$, hence is zero. So $\nabla\pi=\nabla\pi_*$.

The time average against $a$ is there because $\nabla\pi$ is only known through the equation, $\int a\nabla\pi\,dt=\Delta\int aw\,dt+\int a'w\,dt-\operatorname{div}\int ag\,dt$, and each of these three terms lies in a negative Sobolev space.

*Pressure flux.* With $\varphi_R=\varphi(\cdot/R)$, $\chi_R=\varphi_{8R}$, $E_R=\int\chi_R|w|^2$, $A_R=(\int\chi_R|\nabla w|^2)^{1/2}$ and $B_R=\|\varphi_{4R}w\|_6$, Sobolev gives $B_R\le C(A_R+R^{-1}\|w\|_2)$. Split

$$
\varphi_{4R}\pi_*=\sum R_iR_j(\varphi_{4R}g_{ij})+\sum[\varphi_{4R},R_iR_j]g_{ij}.
\tag{10.18}
$$

The commutator measures how much of the pressure inside the ball is produced by flux far outside it. The first sum is bounded in $L^{3/2}$ by $C_T(B_R+1)$. The commutator kernel is at most $C|x-y|^{-3}\min\{|x-y|/R,1\}$, whose $L^{4/3}$ norm is at most $CR^{-3/4}$, and Young's inequality bounds the commutator in $L^{4/3}$ by $C_TR^{-3/4}$. With interpolation,

$$
\Bigl|\int\pi\,w\cdot\nabla\chi_R\Bigr|\le C_TR^{-1}(B_R+1)\bigl[B_R^{1/2}+R^{-3/4}B_R^{3/4}\bigr].
\tag{10.19}
$$

The factor $R^{-1}$ in (10.19) is the size of $\nabla\chi_R$.

*Difference energy.* Pairing (10.15) with $\chi_Rw$ and taking $R$ so large that $\chi_R=1$ near $\operatorname{supp}u$ (so $v=w$ on $\operatorname{supp}\nabla\chi_R$), the transport flux is at most $C_TR^{-1}B_R^{3/2}$ and the Laplacian term $C_TR^{-2}$. Every power of $A_R$ in the fluxes is at most $3/2<2$, so Young's inequality absorbs them:

$$
\tfrac12E_R'+\tfrac12A_R^2\le\|\nabla u\|_\infty E_R+\frac{C_T}R .
$$

The one term that cannot be absorbed is the stretching term $-\int\chi_R(w\cdot\nabla)u\cdot w$, bounded by $\|\nabla u\|_\infty E_R$. It stays on the right because $u$ is the constructed smooth flow, bounded with its gradient on $[0,T]$.

{{c27.gronwall}} from $E_R(0)=0$ gives $E_R(t)\le C_T'/R$, and $R\to\infty$ gives $w=0$.

:::

::: details The Lean declarations

In Lean, Lemma 10.5 is [[NavierStokesR3.WholeSpaceUniqueness.candidate_global_agrees_before_one]], "a global smooth solution with uniformly finite kinetic energy must agree with the candidate at every time strictly before one", with [[NavierStokesR3.WholeSpaceUniqueness.candidate_unique_on_Icc]] as the statement on each $[0,T]$. The competitor class is [[NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution]], which has no support, pressure-growth or derivative assumptions.

:::

## 10.4 Growth, lifespan and viscosity

::: plain
The pieces now give Theorem 1.1. On a circle shrinking to the axis the swirl grows without bound, so no smooth solution continues past time one. A change of scale in space carries the viscosity-one construction to every positive viscosity, with the blowup time unchanged.
:::

### Proof of Theorem 1.1 at viscosity one

The fields solve the equation on $[0,1)$ by (10.5), lie in $C([0,T];H^3)$ for $T<1$, the force is admissible by Lemma 10.3, and the energy is bounded by Lemma 10.4. On the path

$$
x_\tau=\bigl(\sqrt{2X_{\mathrm{in}}\tau},0,0\bigr),\qquad t=1-\tau,
\tag{10.20}
$$

$z=0$ and $q=\tau$, so both cutoffs are one for small $\tau$ and Theorem 3.1(iv) gives

$$
u_\theta(x_\tau,1-\tau)=\tau^{-A}\bigl(e_0+O(\tau^{2h})\bigr)\to+\infty .
\tag{10.21}
$$

The path stays at a fixed point $X=X_{\mathrm{in}}$ of the similarity profile, in the plane of the singular point, so it rides along with the core as it shrinks. With $h=1/200$ the exponent is $A=0.505$, so the swirl factor is about $104.7$ at $\tau=10^{-4}$.

$H^3\hookrightarrow L^\infty$ rules out an $H^3$ continuation through $t=1$, and the same difference-energy argument gives $H^3$ uniqueness, so the maximal classical interval is $[0,1)$. In Lean this is [[NavierStokesR3.H3Comparison.theorem_1_1_with_maximalH3]], with admissible $H^3$ lifespans exactly $(0,1]$. If a global smooth solution with the same data had bounded energy, Lemma 10.5 on every $[0,T]$ would make it equal $u$ on $[0,1)$, contradicting (10.21) and smoothness near $(0,1)$. The force is nonzero, because $f=0$ in (10.13) would force $u=0$.

### Every viscosity

Lengths shrink by $\sqrt\nu$ and time is not rescaled, because the square root of the viscosity is exactly the factor by which diffusion over a unit time spreads. For $\nu>0$ set

$$
u_\nu(x,t)=\sqrt\nu\,u(x/\sqrt\nu,t),\qquad p_\nu(x,t)=\nu\,p(x/\sqrt\nu,t),\qquad f_\nu(x,t)=\sqrt\nu\,f(x/\sqrt\nu,t).
\tag{10.22}
$$

With $y=x/\sqrt\nu$ the residual at viscosity $\nu$ is $\sqrt\nu$ times the viscosity-one residual at $(y,t)$, so $(u_\nu,p_\nu,f_\nu)$ solves the equation at viscosity $\nu$. The support is $\sqrt\nu K$, time is unchanged, and $\partial^\alpha_x\partial^m_tf_\nu=\nu^{(1-|\alpha|)/2}(\partial_y^\alpha\partial_t^mf)(x/\sqrt\nu,t)$. The energies scale by

$$
\|u_\nu(t)\|_2^2=\nu^{5/2}\|u(t)\|_2^2,\qquad \nu\int_0^1\|\nabla u_\nu\|_2^2\,dt=\nu^{5/2}\int_0^1\|\nabla u\|_2^2\,dt .
\tag{10.23}
$$

::: details Checking the powers of the viscosity

Each $x$ derivative brings a factor $\nu^{-1/2}$ from the chain rule. So $\partial_tu_\nu=\sqrt\nu\,\partial_tu$, the transport term $(u_\nu\cdot\nabla_x)u_\nu$ has $\sqrt\nu\cdot\sqrt\nu\cdot\nu^{-1/2}=\sqrt\nu$, the viscous term $\nu\Delta_xu_\nu$ has $\nu\cdot\sqrt\nu\cdot\nu^{-1}=\sqrt\nu$, and the pressure gradient $\nabla_xp_\nu$ has $\nu\cdot\nu^{-1/2}=\sqrt\nu$. For the energy, $|u_\nu|^2$ carries $\nu$ and the substitution $x=\sqrt\nu y$ carries the volume factor $\nu^{3/2}$, giving $\nu^{5/2}$. For the dissipation, $|\nabla u_\nu|^2$ carries $\nu\cdot\nu^{-1}=1$, the volume factor gives $\nu^{3/2}$, and the viscosity in front gives one more $\nu$, again $\nu^{5/2}$.

:::

A competitor $v_\nu$ at viscosity $\nu$ gives $v(y,t)=\nu^{-1/2}v_\nu(\sqrt\nu y,t)$ at viscosity one with $\|v\|_2^2=\nu^{-5/2}\|v_\nu\|_2^2$, which is already excluded. In Lean the rescaling is [[NavierStokesR3.ViscosityScaling.candidate_at_viscosity]].

*Worked example.* For $\nu=10^{-2}$, $\sqrt\nu=0.1$. The Lean support cylinder $r\le1/4$, $|z|\le1/4$ becomes $r\le0.025$, $|z|\le0.025$. The kinetic energy is multiplied by $10^{-5}$, the growth path is $0.1\,x_\tau$, and the swirl on it is $0.1\,\tau^{-A}(e_0+O(\tau^{2h}))$.

## 10.5 The periodic equations

::: plain
The torus statement follows from compact support. Shrink the whole-space solution into one cell of the unit cube, speeding up time to match, and place a copy in every cell. The copies never touch, so the periodic flow is a lattice of identical, isolated vortex events, each blowing up as the original does.
:::

### Corollary 10.6

The rescaling multiplies lengths by a small factor and times by its square, the scaling that preserves the equation, and a time shift keeps the blowup at time one.

For every $\nu>0$ there is a smooth force on $\mathbb T^3\times[0,\infty)$, compactly supported in time, such that the periodic solution with zero datum is smooth on $[0,1)$, $\limsup_{t\uparrow1}\|U(t)\|_{L^\infty(\mathbb T^3)}=\infty$, its velocity and pressure stay in a fixed compact subset of the interior of $Q_0=(-1/2,1/2)^3$, and there is no global smooth periodic solution.

Uniqueness on the torus needs no energy assumption on the competitor. The torus is compact, so a smooth periodic solution is bounded with all derivatives on each finite time interval, and a plain energy estimate with Gronwall's inequality closes the argument.

::: details The compression and periodization

Take the whole-space fields at viscosity $\nu$, supported in $K_\nu=\sqrt\nu K$. Choose $\lambda>1$ with $\lambda^{-1}K_\nu\Subset Q_0$ and set $t_0=1-\lambda^{-2}$. For $t\ge t_0$,

$$
\tilde u(x,t)=\lambda u(\lambda x,\lambda^2(t-t_0)),\qquad \tilde p=\lambda^2p(\lambda x,\lambda^2(t-t_0)),\qquad \tilde f=\lambda^3f(\lambda x,\lambda^2(t-t_0)),
$$

extended by zero for $t<t_0$. Every term of the momentum equation picks up $\lambda^3$, so $\nu$ is unchanged. The extension by zero is smooth because the original fields vanish for a while after $t=0$.

The time shift is chosen so that $\lambda^2(t-t_0)=1$ exactly when $t=1$. The periodic fields are then

$$
U(x,t)=\sum_{k\in\mathbb Z^3}\tilde u(x+k,t),\qquad P_{\mathrm{per}}=\sum_k\tilde p(x+k,t),\qquad F_{\mathrm{per}}=\sum_k\tilde f(x+k,t).
$$

The translates have disjoint supports with a positive gap, so at every point at most one is nonzero and $(U\cdot\nabla)U=\sum_k(\tilde u(\cdot+k)\cdot\nabla)\tilde u(\cdot+k)$. The nonlinear term periodizes exactly. The pressure is periodic, which {{c27.periodic-pressure}} requires. On the rescaled path $\tilde x_\tau=\lambda^{-1}\sqrt\nu x_\tau$, $\tilde t_\tau=1-\lambda^{-2}\tau$,

$$
U_\theta(\tilde x_\tau,\tilde t_\tau)=\lambda\sqrt\nu\,\tau^{-A}\bigl(e_0+O(\tau^{2h})\bigr)\to\infty .
$$

Near the singular point only the zeroth translate is nonzero, so the periodic swirl there is the compressed whole-space swirl.

For two smooth periodic solutions, periodic integration removes transport and pressure, $\frac12\frac d{dt}\|w\|_2^2+\nu\|\nabla w\|_2^2\le\|\nabla U\|_\infty\|w\|_2^2$, and {{c27.gronwall}} gives $w=0$ before $t=1$.

:::

::: details The Lean declarations

In Lean, [[NavierStokesR3.ParabolicScaling.clock]] is $l^2(t-1)+1$, the map from compressed time to original time. The compressed fields pull back the original ones: velocity with weight $l$ (after extending by zero before time zero), pressure with $l^2$, and [[NavierStokesR3.ParabolicScaling.force]] with $l^3$. [[NavierStokes.PeriodicPaper.exists_compression_scale]] finds $l>1$ with $l^{-1}K$ in the open cube $|x_i|<1/2$ and compressed velocity, pressure and force supported in $|x_i|\le1/4$. [[NavierStokesR3.ParabolicScaling.compressedCandidate]] is the compressed candidate, and [[NavierStokes.PeriodicPaper.of_compact_candidate]] periodizes it with [[NavierStokes.PeriodicLocalization.periodize]]. The result satisfies [[NavierStokes.PeriodicPaper.CandidateProperties]], and [[NavierStokes.PeriodicPaper.CandidateProperties.no_global_solution]] excludes every [[NavierStokes.PeriodicPaper.GlobalSmoothSolution]]: by periodic classical uniqueness ([[NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc]]) the global solution agrees with the candidate before time one, so its velocity would extend the candidate's continuously to time one, against `speed_unbounded`.

The clock is the paper's time map written in the other direction: $\lambda^2(t-t_0)=\lambda^2(t-1)+1$ with $t_0=1-\lambda^{-2}$. Two translates of sets in $|x_i|\le1/4$ are at least $1-1/2=1/2$ apart in some coordinate, which is the positive gap the periodization needs.

The uniqueness step reuses LeanPDE's `PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul`, imported from `PDE.Analysis.Evolution.Time.GronwallInterior`. The local consumer is [[NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc]], stated at viscosity one for two smooth periodic velocities and pressures with the same force and initial velocity. On a closed time interval $[a,b]$, compactness bounds $\|\nabla u\|$ by a constant $B$. Periodic integration and differentiation under the cube integral give

$$
E(t)=\int_{[0,1]^3}|u-v|^2,\qquad E'(t)\le 2B E(t)\quad(a<t<b).
$$

From continuity on $[a,b]$, the differential inequality on $(a,b)$ and $E(a)=0$, the LeanPDE theorem concludes $E=0$ on the whole closed interval. Spatial continuity and periodicity then give equality everywhere.

:::

### Worked example: $l=1.25$

At $\nu=1$ the Lean support cylinder has $r\le1/4$, $|z|\le1/4$. With $l=1.25$ it becomes $r\le1/(4l)=0.2$, $|z|\le0.2$, inside $|x_i|\le1/4$. Inverting the clock gives $t=1+(s-1)/l^2$ for an original time $s$, with $l^2=1.5625$. The compressed time $t_0=1-l^{-2}=1-0.64=0.36$ is original time $0$. The Lean fields are at rest for original $|t|\le3/8$, which in compressed time is $t\le1-(5/8)/1.5625=0.6$. The Lean force [[NavierStokesR3.PositiveTimeForce.force]] carries a time cutoff with support in $[1/16,21/16]$, so its compressed support is in $[1-0.6,1+0.2]=[0.4,1.2]$.

![Left, a three by three block of periodic cells on the x2 = 0 slice, each cell containing the same compressed swirl pattern inside a dashed quarter cube, with a dot marking the growth point. Right, the parabolic clock as a straight line of slope l squared through the singular time, with the rest region and the force time support marked.](assets/ch27-torus.png "The periodic construction with $l=1.25$, $\nu=1$. (a) $\log_{10}(1+|U_\theta|)$ on $x_2=0$ for a model compressed swirl $\chi(16r^2)\chi(4z)\,r(r^2+2\tau)^{-A-1/2}$ at $\tau=2\times10^{-3}$, periodized over $\mathbb Z^3$. Solid lines are the cells $|x_i|<1/2$, dashed lines the cubes $|x_i|\le1/4$ that hold every support, dots the growth points. (b) The clock $l^2(t-1)+1$. It fixes $t=1$ and sends $t_0=1-l^{-2}=0.36$ to original time zero. The green bar is the paper's force time support $[t_0,1+l^{-2}]=[0.36,1.64]$.")

Every bright patch in panel (a) stays inside its dashed quarter cube, with empty fluid between neighbouring patches, and that gap is what makes the nonlinear term split cell by cell.

## How the Lean theorems are assembled

The two exported statements live in `NavierStokes/Comparator/Solution.lean`. They restate {{c27.options}} of the problem with the reference quantifiers, and each proof unpacks a theorem of the paper and hands it to a bridge lemma.

```lean
-- from NavierStokes.Comparator.Solution
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  obtain ⟨u, p, f, K, h, hglobal⟩ := NavierStokesR3.theorem_1_1 nu hnu
  exact NavierStokesR3.comparator_of_breakdown h hglobal
```

```lean
-- from NavierStokes.Comparator.Solution
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  obtain ⟨u, p, f, K, h, hglobal⟩ := PeriodicPaper.periodic_corollary nu hnu
  exact ComparatorBridge.option_D_of_paper_candidate h hglobal
```

The challenge file states the same two theorems with `sorry` in place of the proof. The {{c27.comparator}} compares the submitted statements against these.

```lean
-- from ComparatorChallenges.NavierStokes
/-- (C) Breakdown of Navier–Stokes solutions on ℝ³. -/
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  sorry

/-- (D) Breakdown of Navier–Stokes Solutions on ℝ³/ℤ³. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  sorry
```

`NavierStokesExistenceAndSmoothnessRn` asks for a smooth solution on $\mathbb R^3\times[0,\infty)$ that is square integrable at each time and has uniformly bounded kinetic energy. So option (C) says that the constructed data admit no such solution, which is what Lemma 10.5 and (10.21) give. The datum in both proofs is zero, so the force drives all of the breakdown, as the problem's forced formulation allows.

### Whole space

The proof of [[NavierStokes.Comparator.navier_stokes_breakdown_R3]] unpacks Theorem 1.1, and the bridge checks the official conditions: zero initial velocity, a decaying force, and no smooth bounded-energy solution.

::: details What the bridge and Theorem 1.1 contain

[[NavierStokesR3.comparator_of_breakdown]] takes the zero datum and the constructed force in the comparator's argument order. The decay condition comes from compact support, as at the end of Lemma 10.3. A comparator solution with bounded energy is turned into a [[NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution]], which `hglobal` excludes.

[[NavierStokesR3.theorem_1_1]] proves `ProblemStatement.breakdownStatement`: for each $\nu>0$ there are $u,p,f,K$ with [[NavierStokesR3.ProblemStatement.CandidateProperties]] and no global finite-energy solution. Its fields are `velocity_smooth` and `pressure_smooth` before the singular time, `support_compact`, `velocity_support` and `pressure_support` in $K$, `force_smooth` (`ContDiff`), `force_support` (compact support in positive time), `zero_initial_velocity`, `divergence_free`, `navier_stokes`, `energy_bounded` on $[0,1)$ and `speed_unbounded`.

Each field of the record is one sentence of this chapter: `force_smooth` and `force_support` are Lemma 10.3, `energy_bounded` is Lemma 10.4, `speed_unbounded` is (10.21), and `navier_stokes` is the definition (10.5) of the force as the residual.

:::

Theorem 1.1 drops the rest clause from [[NavierStokesR3.theorem_1_1_with_initial_rest]], whose proof is the viscosity step of 10.4:

```lean
-- from NavierStokes.Outline
theorem theorem_1_1_with_initial_rest (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3,
        u (t, x) = 0 ∧ p (t, x) = 0 := by
  -- Step 1 (§4 to §10.3): the flow at viscosity one, at rest for `|t| ≤ 3/8`.
  obtain ⟨u, p, f, K, hc, hrest⟩ := SelectedCandidate.selected_candidate_one_with_initial_rest
  -- Step 2 ((10.22)): the rescaled flow has the properties of Theorem 1.1 at viscosity `ν`.
  have hcν : CandidateProperties ν (scaledVelocity ν u) (scaledPressure ν p)
      (scaledVelocity ν f) ((fun x : ℝ^3 ↦ Real.sqrt ν • x) '' K) :=
    candidate_at_viscosity hc hν
  -- Step 3 (Lemma 10.5): a global solution at viscosity `ν`, rescaled to viscosity one, would be
  -- a global solution for the flow of step 1.
  have hno : ¬ Nonempty (GlobalFiniteEnergySolution ν (scaledVelocity ν f)) :=
    fun ⟨v⟩ ↦ hc.no_global_solution_one ⟨normalizedGlobalSolution hν v⟩
  -- Step 4: the rescaled fields at time `t` are multiples of the fields of step 1 at time `t`.
  refine ⟨_, _, _, _, hcν, hno, fun t ht x ↦ ?_⟩
  simp only [scaledVelocity, scaledPressure, rescale, (hrest t ht _).1, (hrest t ht _).2,
    smul_zero, and_self]
```

The witness is the viscosity-one candidate rescaled by (10.22), with the force scaled like the velocity, and the support $\sqrt\nu K$. A competitor at viscosity $\nu$ is normalized back to viscosity one and handed to [[NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one]]. That theorem is where Lemma 10.5 enters, through [[NavierStokesR3.WholeSpaceUniqueness.candidate_global_agrees_before_one]], and `speed_unbounded` gives the contradiction. The rest clause survives the rescaling because the rescaled fields at time $t$ are multiples of the original fields at the same time $t$, and those are zero for $|t|\le3/8$.

::: details From the local witness to the whole-space candidate

The viscosity-one candidate is [[NavierStokesR3.SelectedCandidate.selected_candidate_one_with_initial_rest]]. It takes the witness [[NavierStokes.SelectedCandidateAssembly.selected_witness]] of Chapter 26 and applies [[NavierStokesR3.SelectedCandidate.of_localized_fields]]. The result is `CandidateProperties 1` for the velocity [[NavierStokes.R3CompactCandidate.velocity]] of the summed potentials, the pressure [[NavierStokes.R3CompactCandidate.pressure]], the force `PositiveTimeForce.force (R3CompactCandidate.compactForce f)` and the set `SpatialLocalization.supportCylinder`. The `energy_bounded` field is [[NavierStokesR3.CompactEnergy.uniform_finite_energy]], and the rest clause is [[NavierStokes.TimeLocalization.activatedVelocity_zero_early]] with its pressure analogue.

In Lean, [[NavierStokes.SelectedCandidateAssembly.Witness]] already contains a spatially periodic candidate: the three cut sums, their [[NavierStokes.JointResidualLimits.AwayExtensions]], and a smooth `forcing` whose jets at $t=1$ are [[NavierStokes.MixedPeriodicAssembly.boundaryLimits]]. The candidate is built by [[NavierStokes.CandidateFromLimits.candidate_properties]] on the activated fields of [[NavierStokes.MixedPeriodicAssembly.periodicVelocity]], so Lemma 10.3 happens on the periodic model first. [[NavierStokes.R3CompactCandidate.of_periodic_local_model]] then extracts the whole-space candidate: a field that vanishes off the support cylinder and agrees on the inner cube with the periodic solution solves the equation, because derivatives are local. [[NavierStokes.R3CompactCandidate.compactForce]] multiplies the periodic force by `outerCutoff`, the spatial cutoff dilated by two, which selects one cell. Finally [[NavierStokesR3.PositiveTimeForce.force]] multiplies by a time cutoff equal to one on $[3/8,1]$ and supported in $[1/16,21/16]$. This changes nothing on $[0,1)$, where the fields are at rest before $3/8$, and gives the positive-time compact support that `force_support` demands.

:::

### Torus

The proof of [[NavierStokes.Comparator.navier_stokes_breakdown_periodic]] obtains the periodic paper statement and hands it to the bridge [[NavierStokes.ComparatorBridge.option_D_of_paper_candidate]], which supplies the zero datum, derives the periodic force condition from the candidate, and converts a comparator solution into a [[NavierStokes.PeriodicPaper.GlobalSmoothSolution]]. The paper statement is Corollary 10.6:

```lean
-- from NavierStokes.Periodic.Paper.Theorem
theorem periodic_corollary : breakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, _, hrest⟩ :=
    NavierStokesR3.theorem_1_1_with_initial_rest ν hν
  obtain ⟨l, hl, hK, hu, hp, hf⟩ := exists_compression_scale hc
  have hcompressed := NavierStokesR3.ParabolicScaling.compressedCandidate hc hrest hl
  have hperiodic := of_compact_candidate hcompressed hK hu hp hf
  exact ⟨_, _, _, _, hperiodic, hperiodic.no_global_solution hν⟩
```

::: details The steps in Lean

In [[NavierStokes.PeriodicPaper.periodic_corollary]], the rest clause makes the zero extension before $t_0$ smooth, [[NavierStokes.PeriodicPaper.exists_compression_scale]] picks $l$, [[NavierStokesR3.ParabolicScaling.compressedCandidate]] applies the clock and [[NavierStokes.PeriodicPaper.of_compact_candidate]] periodizes. [[NavierStokes.PeriodicPaper.CandidateProperties.no_global_solution]] is the Gronwall argument on the torus. Its `CandidateProperties` record `support_interior` ($K$ in the open fundamental cube), periodicity, the time support of the force and `speed_unbounded`.

[[NavierStokesR3.theorem_1_1_with_dissipation]] proves the energy identities of Lemma 10.4 for the same fields that enter both chains.

The underscore in the first `obtain` discards the whole-space no-solution statement. The torus proof does not use it. It proves its own exclusion with the periodic uniqueness argument, which is simpler and needs no energy hypothesis.

:::
