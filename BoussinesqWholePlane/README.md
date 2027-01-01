# Finite-time blowup for the unforced inviscid Boussinesq equations on the whole plane

This library is a Lean 4 proof that the inviscid two-dimensional Boussinesq system without force,

$$
\partial_t u+(u\cdot\nabla)u+\nabla p=\theta e_2,\qquad
\partial_t\theta+u\cdot\nabla\theta=0,\qquad \nabla\cdot u=0,
$$

has a classical solution on $\mathbb R^2\times(-a,T)$, smooth and of finite energy, whose temperature
gradient norm and velocity derivative norm at the stationary origin both tend to infinity as $t$ approaches
the finite time $T$ from below.
It concerns the BlowupZoo entry
[2D Boussinesq without boundary](https://lean-dojo.github.io/BlowupZoo/zoo/boussinesq-2d-open.html)
and the review request in [issue #5](https://github.com/lean-dojo/BlowupZoo/issues/5).

Entry points:

* the full theorem, [`finite_time_blowup`](Proof/Solution.lean#L164), whose statement
  [`FiniteTimeBlowup`](Proof/Problem.lean#L299) is defined over Mathlib alone;
* its Euclidean corollary [`unforced_blowup`](Solution.lean);
* the same corollary for the solution class of PDEAtlas, [`pdeAtlas_blowup`](Atlas.lean).

The mathematical argument has not been peer reviewed. See [Review status](#review-status-credits-and-licence).

## What we prove

### Three statements

| Theorem | Where | How to check it |
| --- | --- | --- |
| `BoussinesqWholePlane.finite_time_blowup : Cauchy.FiniteTimeBlowup` | statement in [Proof/Problem.lean](Proof/Problem.lean), proof in [Proof/Solution.lean](Proof/Solution.lean) | `lake build BoussinesqWholePlane`; statement file for Comparator: [BoussinesqWholePlaneCauchy.lean](../ComparatorChallenges/BoussinesqWholePlaneCauchy.lean) |
| `BoussinesqWholePlane.unforced_blowup` | [Solution.lean](Solution.lean) | `lake build BoussinesqWholePlane`; statement file for Comparator: [BoussinesqWholePlane.lean](../ComparatorChallenges/BoussinesqWholePlane.lean) |
| `BoussinesqWholePlane.pdeAtlas_blowup` | [Atlas.lean](Atlas.lean) | `lake build BoussinesqWholePlane` |

The full theorem gives uniform bounds and a maximal time. It proves uniqueness of velocity and
temperature in the two comparison classes defined below. It does not compare pressures. The Euclidean
and PDEAtlas corollaries retain the existence and blowup conclusions. Their proofs use the fields of
the full theorem, but their statements do not include uniqueness.

### The solution class

In all three statements the solution is classical. Velocity, temperature and pressure are jointly
$C^\infty$ on the open set $\mathbb R^2\times(-a,T)$ with $a>0$ and $T>0$, the pressure is one of the
unknowns, and the three equations hold at every point of this set, in particular at time zero. The buoyancy
term is $\theta e_2$ with coefficient one in the vertical momentum equation. There is no boundary, external
force, viscosity or thermal diffusion. For $0\le t<T$:

* the velocity and the temperature are square integrable, and so is every spatial derivative of every order;
* the temperature has compact support; no such statement is made for the velocity;
* the origin is a stationary particle, $u(0,t)=0$.

The data at time zero are therefore smooth, divergence free and in $H^m(\mathbb R^2)$ for every $m$.

### The scalar theorem

[`FiniteTimeBlowup`](Proof/Problem.lean#L299) is written for four real functions $u,v,\theta,p$ of
$(t,z)$ with $z=(x,y)\in\mathbb R\times\mathbb R$, where $(u,v)$ is the velocity. It asserts that
there are $a,T,R>0$, such functions, and two sequences of times $r_n,l_n$ with all of the following.

1. **Smoothness.** Each of $u,v,\theta,p$ is $C^\infty$ on the strip $-a<t<T$.
2. **Equations.** [`Solves`](Proof/Problem.lean#L84) holds at every point of the strip:
   $D_tu+\partial_xp=0$, $D_tv+\partial_yp=\theta$, $D_t\theta=0$, $\partial_xu+\partial_yv=0$,
   with $D_t=\partial_t+u\partial_x+v\partial_y$.
3. **Uniform bounds and time regularity in $L^2$.** [`SmoothL2`](Proof/Problem.lean#L121) holds for each
   $f$ among $u,v,\theta,\partial_xp,\partial_yp$. There is one constant $C$ such that, for all $t$ in
   $(-a,T)$, $f(t,\cdot)$ is square integrable with $\int f(t,z)^2dz\le C$ and
   $\lvert f(t,z)\rvert\le C$ for all $z$. The map $t\mapsto f(t,\cdot)$ is a $C^\infty$ curve in
   $L^2(\mathbb R^2)$ on $(-a,T)$, and so are, for every $n$, the $n$-th space-time derivative tensor and the
   $n$-th spatial derivative tensor of $f$. Thus the fields themselves are bounded up to $T$, and each
   derivative is bounded in $L^2$ on every compact subinterval of $(-a,T)$.
4. **Conserved structure.** [`Preserved`](Proof/Problem.lean#L140) holds for $0\le t<T$:
   $u,v,\theta$ are odd under $z\mapsto-z$; $\theta(t,z)=0$ when $\Vert z\Vert>R$; $u(t,0)=v(t,0)=0$;
   the function $y\theta(t,z)$ is integrable and
   $\tfrac12\int(u^2+v^2)dz-\int y\theta dz$ has the same value as at $t=0$; and for every continuous
   $\varphi$ with $\varphi(0)=0$ the integral $\int\varphi(\theta(t,z))dz$ exists and has the same value as
   at $t=0$.
5. **Singular limits.** [`Singular`](Proof/Problem.lean#L171): as $t\to T$ from below,
   $-\partial_y\theta(t,0)\to+\infty$ and $(T-t)^2(-\partial_y\theta(t,0))\to+\infty$, and
   $M(t)\to+\infty$, where $M(t)$ is the largest absolute value of the four first spatial derivatives of
   $u$ and $v$ at $(t,0)$. These are limits through all $t<T$, not along a sequence. Moreover $r_n$ is
   strictly increasing with $0<r_n<l_n<r_{n+1}<T$ and $r_n\to T$; the vorticity
   $\omega=\partial_xv-\partial_yu$ at the origin satisfies $\omega(r_n)\to-\infty$,
   $\omega(l_n)\to+\infty$ and $(T-l_n)\omega(l_n)\to+\infty$; the velocity gradient satisfies
   $(T-r_n)M(r_n)\to0$; and $t\mapsto\omega(t)$ is not integrable on $(0,T)$.
6. **Sobolev norms.** [`Breakdown`](Proof/Problem.lean#L198): for $0\le t<T$ every spatial derivative tensor
   of $u,v,\theta$ is square integrable. With $S_m(f,t)$ the sum over $n\le m$ of
   $\int\Vert D_z^nf(t,z)\Vert^2dz$, for every integer $m\ge3$ one has $S_m(\theta,t)\to\infty$,
   $(T-t)^4S_m(\theta,t)\to\infty$ and $S_m(u,t)+S_m(v,t)\to\infty$ as $t\to T$ from below.
7. **No local extension.** [`Nonextension`](Proof/Problem.lean#L209): if a function $g$ equals $\theta$ at
   the points with $0<t<T$ of some neighbourhood of $(T,0)$, then $g$ is not $C^1$ at $(T,0)$.
8. **Uniqueness and maximal time.** [`Maximal`](Proof/Problem.lean#L277), described next.

Two classes of competitors are used.

* [`Regular`](Proof/Problem.lean#L230) with parameter $b$, on a closed interval $[0,b]$: the four fields
  are $C^1$ in space-time at every point with $0\le t\le b$; each of $u,v,\theta$ and its two first spatial derivatives
  has an $L^2$ norm bounded uniformly for $t$ in $[0,b]$; $u$ and $v$ are bounded for $0\le t\le b$; and the
  equations hold there. Nothing is assumed about the size of the pressure.
* [`ClassicalH2`](Proof/Problem.lean#L250) with parameter $T$, on $[0,T)$: $u,v,\theta$ are $C^2$ in
  space-time and $p$ is $C^1$ at every point with $0\le t<T$; for $n\le2$ the $n$-th spatial derivative
  tensor of each of $u,v,\theta$ is a continuous curve in $L^2$ on $[0,T)$; and the equations hold there.
  This class requires no uniform bound as $t\to T$ from below.

`Maximal` says: the solution of the theorem is in `ClassicalH2 T` and in `Regular b` for every $b$ in
$[0,T)$. For any fields $U,V,\Theta,P$ with $U=u$, $V=v$, $\Theta=\theta$ at $t=0$
([`Agree`](Proof/Problem.lean#L263), an equality at every point):

* if they are in `ClassicalH2 T`, they agree with $u,v,\theta$ for all $t$ in $[0,T)$, and $\Theta$ is not
  $C^1$ at $(T,0)$;
* if they are in `Regular b` for some $b$, then $b<T$ and they agree with $u,v,\theta$ on $[0,b]$;
* if they are in `Regular b` for every $b$ in $[0,T)$, then $\Theta$ is not $C^1$ at $(T,0)$.

So within these classes the velocity and the temperature are determined by the data, and no solution with
these data is in the class `Regular` on $[0,T]$. The pressures are not compared.

### The Euclidean corollary

[`unforced_blowup`](Solution.lean) is stated for $U:E\to\mathbb R\to E$ and
$\Theta,P:E\to\mathbb R\to\mathbb R$ with $E$ the Euclidean plane `EuclideanSpace ℝ (Fin 2)`; the order of
the arguments is space, then time, and the basis indices are 0 and 1. It asserts the solution class above
(joint smoothness, the three equations with `fderiv`, `deriv` and the gradient, and the three properties
for $0\le t<T$) together with

$$
(T-t)^2\Vert\nabla\Theta(0,t)\Vert\to\infty,\qquad
\Vert\nabla\Theta(0,t)\Vert\to\infty,\qquad
\Vert D_xU(0,t)\Vert\to\infty\qquad(t\to T,\quad t<T),
$$

and the non-extension clause for $\Theta$ at $(0,T)$. The norm of $D_xU$ is the operator norm.

It asserts **existence only**. Each square integrability clause is for one time at a time. There is no bound
uniform in time, no continuity in time with values in a Sobolev space, no common support radius, no odd
symmetry, no sign for the vertical temperature gradient, no conservation law, no statement on vorticity or on Sobolev norms, and no uniqueness or maximality clause.
Clauses 3 and 8 of the scalar theorem give time regularity and a comparison with other solutions.
To identify a solution supplied by a separate local existence theorem, one would also need to check
that it satisfies the comparison hypotheses. That step is not formalized. The two
theorems are separate existential statements. That they describe the same fields is visible in the proof
[`euclidean_blowup`](Proof/VectorMain.lean#L57), which obtains its fields from `finite_time_blowup`, but it
is not itself stated as a theorem.

### The PDEAtlas version

[`pdeAtlas_blowup`](Atlas.lean) states the Euclidean corollary for a `Boussinesq.BoussinesqFields` record
`s` of [PDEAtlas](https://github.com/lean-dojo/PDEAtlas), with `Boussinesq.IsClassicalSolutionOn s (Ioo (-a) T)`
in place of the three displayed equations. The adapter derives the differentiability in time which that
predicate requires from joint smoothness on the open strip, and identifies the vertical vector
$\theta e_2$ with `Boussinesq.buoyancyForce`. The remaining clauses are unchanged.

### What is not claimed

* The theorem does not assert compact support or Schwartz decay of the velocity at any time. The correction terms
  of the construction and their derivatives are controlled in $L^2$ and in the uniform norm, without any
  weight at infinity.
* The data are not given by a formula. They are the time slice of a limit of infinitely many stages, and
  the sizes involved are not effective.
* No rate for the velocity gradient through all times. It tends to infinity at the origin, but by clause 5
  $(T-r_n)M(r_n)\to0$ along the return times, while $(T-l_n)M(l_n)\to\infty$ along the times $l_n$, because
  $\lvert\omega\rvert\le2M$.
* The second limit is not a power law better than $(T-t)^{-2}$. The proof bounds
  $(T-t)^2(-\partial_y\theta)$ below by a constant times $1/\delta_k^2$ minus a constant. With the scales
  chosen here this grows like a power of $\log(1/(T-t))$, a remark which is not stated in Lean.
* The non-extension clause and the unboundedness of the Euclidean gradient norm follow from the first
  limit in clause 5. They are not independent assertions.
* Uniqueness is within `Regular` and `ClassicalH2`. Neither is the class $C([0,b];H^m)$, $m>2$, of the
  literature. They ask for fewer square integrable derivatives, but they require a pressure that is $C^1$
  in space-time, and velocity and temperature that are $C^1$ (`Regular`) or $C^2$ (`ClassicalH2`) in
  space-time, in the two-sided sense also at the endpoints: $0$ and $b$ for `Regular`, $0$ for
  `ClassicalH2`. The passage from a Sobolev class of the literature to these classes is not formalized.
  Both classes contain only solutions of finite energy, which excludes accelerating changes of frame.
  Nothing is said about weak solutions.

## Comparison with the source and with the open problem

### The source

The source is the proof companion of the original development,
[Whole-plane-Boussinesq.pdf](https://github.com/aravindkarthigeyan/boussinesq-whole-plane/blob/e2a9024860140d24622c9a0598fb8f8f41c906dd/output/pdf/Whole-plane-Boussinesq.pdf)
in [boussinesq-whole-plane at e2a9024](https://github.com/aravindkarthigeyan/boussinesq-whole-plane/tree/e2a9024860140d24622c9a0598fb8f8f41c906dd).
It was written by the same development as the Lean proof and is not a published paper. Theorem 1.1 and
equations (1.1)–(1.2) are on p. 4; the comparison classes (§1.1) and the oscillation statement (1.3) are on
p. 5; the conservation laws (15.9)–(15.10) are on p. 74; the Sobolev rates (18.2) are on p. 84; the Euclidean
formulation is the running text of §18.2 on p. 85, which is not a numbered statement.

In the vocabulary of [ComparatorChallenges/README.md](../ComparatorChallenges/README.md):

* **`finite_time_blowup`, challenge BoussinesqWholePlaneCauchy: faithful.** `FiniteTimeBlowup` states
  Theorem 1.1 with the definitions it refers to (the classes of §1.1, (15.9)–(15.10), (18.2)), and in
  addition the clauses (1.3) of §1.2, which the companion proves for the same solution. The
  [statement file](../ComparatorChallenges/BoussinesqWholePlaneCauchy.lean) repeats the definitions of
  [Proof/Problem.lean](Proof/Problem.lean), so that it depends on Mathlib alone, and its
  [configuration](../ComparatorChallenges/BoussinesqWholePlaneCauchy.json) names the theorem to be compared.
* **`unforced_blowup`, challenge BoussinesqWholePlane: a selected consequence.** It states the part of
  Theorem 1.1 that §18.2 translates to Euclidean notation, with the stationary origin from item 2 of the
  theorem. The [statement file](../ComparatorChallenges/BoussinesqWholePlane.lean) follows
  `BoussAudit.Euclidean` in `tools/BoussClaim.lean` of the original repository.
* **`pdeAtlas_blowup`: an additional formal result.** It has no printed counterpart beyond the remark in
  §18.2 that the notation is that of the PDEAtlas model.

Differences between the companion and the Lean statements:

* The companion writes $(t,x)$ with $x=(x_1,x_2)$. The scalar Lean statement uses `ℝ × (ℝ × ℝ)` in the
  same order; the Euclidean one uses space, then time.
* The matrix norm of Theorem 1.1 is the largest absolute entry. This is
  [`gradientNorm`](Proof/Problem.lean#L153). The support radius $R$ refers to the maximum norm on
  `ℝ × ℝ`. In the Euclidean corollary the operator norm of $D_xU$ and the Euclidean norm of
  $\nabla\Theta$ are used; they dominate the scalar quantities, so the limits transfer.
* The quantity $S_m$ of (18.2), the square of a norm equivalent to the $H^m$ norm, is
  [`spatialMass`](Proof/Problem.lean#L190): the sum of the squared $L^2$ norms of the derivative tensors of
  orders $0,\dots,m$, each with its operator norm.
* Non-integrability of the vorticity is written as the negation of `IntegrableOn`.
* The companion was written for Lean 4.34.1 and names the modules `Ten/Bouss<Name>.lean` with namespace
  `Ten.Bouss`. Here they are `Proof/<Name>.lean` with namespace `BoussinesqWholePlane`, on the toolchain of
  this repository; `Ten/Bouss.lean` became `Proof/Overview.lean`. Pages 87–89 of the companion describe
  checks of the original development, not of this port.
* Both challenge files import only Mathlib. The short statement follows a specification from the same
  project. The full statement copies the library definitions. Comparator checks agreement with these
  definitions. Reviewers should also compare the definitions themselves with the mathematical question.

### The open problem

The entry [boussinesq-2d-open](https://lean-dojo.github.io/BlowupZoo/zoo/boussinesq-2d-open.html) asks
whether smooth solutions of the inviscid system on the whole plane, without force, stay smooth for all
time or can become singular in finite time. Its data are "smooth data of finite energy, for example
$(u_0,\theta_0)\in H^m(\mathbb R^2)$ with $m>2$".

* **Domain, force, dissipation.** The fields are defined on all of $\mathbb R^2$, the equations hold at
  every point, the integrals are with respect to Lebesgue measure on the plane, and the system is the one
  displayed on the page. The auxiliary angles of the proof are variables of the construction; the physical
  plane has no periodicity.
* **Data.** The data are smooth with every spatial derivative in $L^2$, hence in $H^m$ for every $m$, and of
  finite energy. This meets the wording of the page. It is weaker than a statement for compactly supported
  or Schwartz data, which the page does not ask for.
* **Which solution.** The question is about the solution determined by its data. PDEAtlas has no local
  theory on the whole plane, so the Lean statement carries its own classes: clause 8
  gives uniqueness and a finite maximal time in `Regular` and `ClassicalH2`, with the caveats listed under
  [What is not claimed](#what-is-not-claimed).
* **Singularity.** The gradients of temperature and velocity are unbounded at one point, every $H^m$ norm
  with integer $m\ge3$ diverges, and the temperature has no $C^1$ extension at $(T,0)$.

This is what the Lean theorem states. Whether it settles the entry is for the maintainers and for readers
of the statement to decide. No such decision is claimed here.

## Relation to the periodic construction

Xi Chen, Hedong Hou and Haoling Xiang, *On finite-time blow-up of the 2D inviscid Boussinesq equations*,
[hexagon:2611.00792v1](https://hexagonmath.org/abs/2611.00792), consider the same system, their equation (B)
on p. 1, on the torus $\mathbb T^2$. Their Theorem 1.1 (pp. 1–2) gives odd, mean-zero smooth periodic data
whose unique smooth solution has a finite maximal time, with the temperature gradient at the stationary
origin unbounded in the sense of an upper limit.

What is taken from that paper is the mechanism: a wave carried by a shear whose strength grows linearly in
time returns with a larger temperature gradient and a smaller inclination, and then serves as the next
shear; infinitely many such returns accumulate at a finite time.

What is different here:

* The domain is the plane. A periodic flow which is not zero has infinite energy on $\mathbb R^2$, so the
  periodic solution cannot be used. Each wave is cut off in space by a compactly supported mask.
* Cutting off destroys exactness. The equations are restored on the whole plane by a correction which is
  not periodic and not compactly supported, and which is estimated in $L^2(\mathbb R^2)$ and in the uniform
  norm at once. Finite energy and the square integrability of all derivatives come out of this.
* Periodicity survives only in auxiliary phase variables, one for each wave. In material coordinates the
  fields are restrictions to a plane of functions of the particle label and the phases, periodic in the
  phases only.
* The gradients of temperature and velocity at the origin both tend to infinity through all times.

The periodic theorem is not a hypothesis of this proof and is not formalized here.

## The idea of the proof

This section follows the order of the construction. Link texts are the short names of the declarations.
Times $\tau_j$, $s_j$, $S_\ast$ below refer to the construction; the theorem uses the shifted time
$t-\tau_1/2$, so that $T=S_\ast-\tau_1/2$.

### 1. An exact model of an accelerating shear

Fix a small inclination $\delta>0$ and a speed scale $g>0$. Put $L=\sqrt{1-\delta^2}$, $\rho=\sqrt L$,
$\nu=(\delta,L)$, $e=(L,-\delta)$ and $G=g^2$. The fields

$$
u(t,x)=\delta G(t-\tau)(\nu\cdot x)e,\qquad
\theta(t,x)=-G(\nu\cdot x),\qquad
p(t,x)=-\tfrac12GL(\nu\cdot x)^2
$$

solve the system: the advection terms vanish because $e\cdot\nu=0$, and $\delta e-L\nu=-e_2$ gives the
momentum equation. The temperature gradient is $-G\nu$, so $-\partial_2\theta=GL>0$: the stratification is
unstable. The velocity gradient is a rank-one shear which grows linearly in time,

$$
D_xu=gS(\xi),\qquad S(\xi)=\frac{\xi}{\rho}e\otimes\nu,\qquad \xi=\delta\rho g(t-\tau).
$$

These fields have infinite energy and only serve as a model. In the construction a *stage* is an exact
solution whose gradients at one label, the central one, stay within $\delta^{10}g$ and $\delta^{10}G$ of
this model for $0\le\xi\le3$. The model matrix is [`target`](Proof/Transit.lean#L481) and the condition is
[`Dominant`](Proof/Transit.lean#L1038).

### 2. A wave on the shear and its return

Add a wave with phase covector $k$, vorticity amplitude $A$ and temperature amplitude $B$. The covector is
transported, $\dot k=-(D_xu)^{\mathsf T}k$, and starting from $k(\tau)=(1,0)$ in the model

$$
k(\xi)=\Bigl(1-\frac{\xi^2}{2},-\frac{L\xi^2}{2\delta}\Bigr).
$$

The amplitudes satisfy $\dot A=k_1B$ and $\dot B=\beta A/\lvert k\rvert^2$, where
$\beta=-\nabla\theta\cdot k^\perp$ is constant in time and equals $GL$ in the model. With an amplitude
factor $\eta$, the wave changes the gradients at the central label by

$$
\Delta(D_xu)=\eta\frac{A}{\lvert k\rvert^2}k^\perp\otimes k,\qquad
\Delta(\nabla\theta)=\eta Bk .
$$

While $k_1>0$ both amplitudes grow. Then $k_1$ changes sign and $A$ comes back to zero. A *return* is the
time $\tau'$ at which $A$ crosses zero from above. The proof shows
([`occurrence`](Proof/IncidentReturn.lean#L92), [`unique_return`](Proof/Return.lean#L128),
[`next`](Proof/Transit.lean#L855)):

* the return exists, with $\xi(\tau')$ between $1.9$ and $2.1$; the ratio that decides it follows a Riccati
  equation whose limiting solution is the cubic [`model`](Proof/Riccati.lean#L49), $\xi^2(2-\xi)/4$;
* at the return, $k/\lvert k\rvert=-(\delta',L')$ with $2\delta/5\le\delta'\le3\delta/5$, so the wave
  contributes $-G'\nu'$ to the temperature gradient, where $G'=\eta B\lvert k\rvert$, and nothing to the
  velocity gradient at leading order;
* up to the time $\tau+1/g$ the size $\eta B\lvert k\rvert$ of the same wave is at most
  $2G'\exp(-1/(32\sqrt\delta))$ ([`factor`](Proof/Transit.lean#L752), [`gain`](Proof/Gain.lean#L128)), and
  it never exceeds $12G'$ on the interval of the stage;
* a pressure coefficient keeps one sign from $\tau+1/g$ on ([`sign`](Proof/CovectorSign.lean#L135)).

[`Reentry`](Proof/Transit.lean#L764) records these facts in the form used later. After the return $A$
becomes negative and grows linearly, and the velocity gradient of the wave is again of the form $g'S'$: the
returned wave is the next accelerating shear, with inclination $\delta'$
([`returned`](Proof/Transit.lean#L1209) is the rescaled wave, and
[`dominant`](Proof/Transit.lean#L1420) gives the condition of step 1 for the next stage).

The new level $G'=g'^2$ is not produced by the dynamics. The amplitude $\eta$ is free, and $g'$ is chosen
as large as needed. The exponential factor is used for something else: it makes the new wave negligible at
all earlier times, which is what allows infinitely many waves to be added without destroying the earlier
estimates.

### 3. Infinitely many returns in finite time

Stage $j$ has a return time $\tau_j$ and is used up to $s_j=\tau_j+3/(\delta_j\rho_jg_j)$. The next wave
is inserted on the whole interval $[0,s_j]$, so stage $j+1$ is an exact solution on $[0,s_j]$. The next
return lies between $\tau_j$ and $s_j$, and $s_{j+1}<s_j$. Hence $\tau_j$ increases, $s_j$ decreases, and
$S_\ast=\sup_j\tau_j$ satisfies $\tau_j<S_\ast<s_j$ for all $j$
([`stamp`](Proof/Steps.lean#L463), [`expiry`](Proof/Steps.lean#L468), [`rising`](Proof/Steps.lean#L471),
[`falling`](Proof/Steps.lean#L474), [`after`](Proof/Steps.lean#L493)). The terminal time is finite because
the intervals are nested, and the gradients are unbounded because $g_j\to\infty$
([`grows`](Proof/Steps.lean#L528)). The scales are $g_j=\exp(1.1^{i})$ with $i$ the index of the stage, and
$(2/5)^i\le\delta_j\le(3/5)^i$ ([`Slot`](Proof/Choice.lean#L456)).

All conditions that one insertion needs are inequalities between such double exponentials. They hold
together for all large indices: [`ready`](Proof/Choice.lean#L939) is one intersection of finitely many
"eventually" statements, and [`exists`](Proof/Steps.lean#L71) records the resulting starting index. The
recursion is then explicit. [`seed`](Proof/Steps.lean#L408) inserts the first wave into the fluid at rest
with zero temperature, [`extend`](Proof/Steps.lean#L309) shows that every stage admits a next insertion, and
[`run`](Proof/Steps.lean#L444) is the sequence of stages, defined by recursion and classical choice. There
is no circular choice of constants: the threshold depends on absolute constants only.

### 4. Material coordinates

The unknown of a stage is the displacement $X(t,y)$ of the particle with label $y$, with $X(0,y)=0$,
together with a temperature $\Theta(y)$ which does not depend on time. Write $F=I+D_yX$
([`frame`](Proof/Displacement.lean#L90), [`area`](Proof/Displacement.lean#L93)). The equations become

$$
\det F=1,\qquad F^{\mathsf T}\bigl(\partial_t^2X-\Theta e_2\bigr)\in\overline{\lbrace\nabla q\rbrace},
$$

that is, the flow preserves area and the pulled-back force is a gradient, the gradient of minus the
pressure in labels. This is [`Exact`](Proof/Newton.lean#L700). Transport of temperature is automatic.

The second condition is posed in $L^2(\mathbb R^2;\mathbb R^2)$. Let
[`gradients`](Proof/Leray.lean#L127) be the space of gradients of functions in $H^1(\mathbb R^2)$,
and [`free`](Proof/Leray.lean#L140) its orthogonal complement. The momentum condition is membership in the
complement of `free`, which is closed. The pressure is removed by this orthogonal projection only: no
inverse Laplacian or Biot–Savart kernel is used, and the pressure is never required to be square
integrable. Stream functions occur only in explicit formulas, for the corrections of an inserted wave
([`stream`](Proof/Insert.lean#L77)). Smooth elements of `free` are divergence free and smooth elements of its complement are curl
free ([`divergence_H`](Proof/Leray.lean#L299), [`curl_H`](Proof/Leray.lean#L318)).

### 5. Localization and the auxiliary angles

A wave of wavelength $\mu$ changes the displacement by $O(\mu)$ and the gradients by $O(1)$. To keep the
energy finite it is multiplied by a mask whose restriction to the physical plane has compact support
([`Canvas`](Proof/Canvas.lean#L749)). Its oscillation is a fixed periodic profile, whose slope is equal to
one at the centre and has a small negative part ([`profile`](Proof/Canvas.lean#L558)); the smallness of the
negative part is needed for the one-sided pressure bound of step 6.

The profile is evaluated at a phase $n\cdot y/\mu$. Instead of composing, the proof adds one real variable
for each wave. Fields are functions on a parameter space $P=\mathbb R^2\times\mathbb R^d$, periodic with
period one in the $d$ added variables only ([`Repeats`](Proof/Fiber.lean#L1391),
[`nextPeriods`](Proof/Fiber.lean#L1423)), and the physical field is the restriction to the plane
$y\mapsto\iota y$, where each new wave replaces $\iota$ by $y\mapsto(\iota y,n\cdot y/\mu)$
([`tower`](Proof/Angle.lean#L1217)). For the fluid at rest, before the first wave, the period set is
$\lbrace0\rbrace$, and each insertion adds a factor $\mathbb Z$ in the new variable only, so there is never a
period in a physical direction.

Functions of the parameters are measured in a norm of Gevrey type,
$\sum_nr^n(n!)^{-2}\sup\lvert D^nf\rvert$ ([`Bound`](Proof/Fiber.lean#L881)), in two forms: uniformly
([`Mult`](Proof/Leray.lean#L1072)), and in $L^2$ of the restriction to every translate of the physical plane
([`Energy`](Proof/Leray.lean#L1061)). A field supported in the mask has the second bound whenever it has the
first ([`energy`](Proof/Footprint.lean#L201)). Conversely, for periodic fields a bound in the Hilbert space
gives point values, at half the Gevrey radius or less, with a constant that depends on that radius and on
the number $d$ of added variables but not on the frequency $1/\mu$
([`point_exists`](Proof/Fiber.lean#L497), [`jet_bound`](Proof/Fiber.lean#L1574),
[`embed`](Proof/Fiber.lean#L1727)).

The localized wave is not an exact solution. It is a [`Trial`](Proof/Newton.lean#L663): a displacement
together with two defects,

$$
\nabla\cdot U=1-\det F,\qquad
F^{\mathsf T}\bigl(\partial_t^2X-\Theta e_2\bigr)-E\in\overline{\lbrace\nabla q\rbrace},
$$

where the flux $U$ and the momentum error $E$ are square integrable. For a wave inserted into an exact
stage, explicit first-order corrections leave defects of size $\mu^2$ times a cost depending on the older
scales ([`areaLaw`](Proof/Insert.lean#L219), [`trial`](Proof/Insert.lean#L679)). The area defect is kept
as the divergence of an $L^2$ flux throughout. It is never inverted by solving a divergence equation for
a general right-hand side, which is not always possible in $L^2$ of the plane.

### 6. The correction preserves the equations

*The linear step.* Look for a new displacement $X+Z$ with $Z=FW$ and $W=U+V$, where $V$ is in `free`. By the
Piola identity ([`piola`](Proof/Displacement.lean#L507)),

$$
\det(F+DZ)=\det F+\nabla\cdot\bigl((\mathrm{adj}F)Z\bigr)+\det DZ,
$$

and here $(\mathrm{adj}F)Z=(\det F)W=(1-\nabla\cdot U)W$ while $\nabla\cdot W=\nabla\cdot U$. The
first-order term therefore cancels the area defect whatever $V$ is. The new defect is the divergence of
$(\nabla\cdot U)W$ minus $\det DZ$, which is quadratic in small quantities and again the divergence of an
$L^2$ field ([`repair_area`](Proof/Displacement.lean#L521)). The field $V$ is used for the momentum
equation: projected onto `free`, its linearization is a second-order equation in time,

$$
\Pi\bigl(F^{\mathsf T}\partial_t^2(FV)-C^{\mathsf T}FV\bigr)=\text{given},\qquad V(0)=V(s_j)=0,
$$

with $\Pi$ the projection onto `free` and $C$ the spatial derivative of the force
$\partial_t^2X-\Theta e_2$. It is solved with zero values of $V$ at both ends of the time interval
$[0,s_j]$ on which the wave is inserted. A one-sided bound on the quadratic form of $C$, which expresses the sign of the
pressure Hessian, makes the operator coercive ([`pressure_op`](Proof/Leray.lean#L1488)); existence, uniqueness and
bounds are [`strong`](Proof/JacobiStrong.lean#L96) and [`unit_operator`](Proof/JacobiOperator.lean#L138),
the dependence on parameters is [`gevrey_jacobi`](Proof/JacobiGevrey.lean#L85), and the version on the
family of planes is [`inverse`](Proof/Field.lean#L1160). Because the correction vanishes at time zero but
its time derivative does not, every correction changes the initial velocity. The data of the final solution
are read off at the end; they are not prescribed.

The gradient term created by the update is absorbed in the pressure: the algebra is
[`repair_momentum`](Proof/Displacement.lean#L818).

*The iteration.* One step turns a trial into a trial whose defects are quadratic in the correction
([`update`](Proof/Newton.lean#L922)). It loses one derivative, which is paid by a smaller radius in the
Gevrey norm, at the price $4r/(r-s)^2$ of [`tax`](Proof/Fiber.lean#L1156). With radii decreasing to half
the initial one the defects decrease geometrically ([`step`](Proof/Dense.lean#L800)) and the corrections
are summable ([`converge`](Proof/Dense.lean#L971)). In the limit the area defect is zero, because it is
the limit of divergences of fluxes that tend to zero, and the momentum condition holds, because the
complement of `free` is closed ([`limit`](Proof/EndpointPlane.lean#L596)). The result is
[`endpoint`](Proof/Dense.lean#L1007): an exact displacement $X+Z$ with $Z$ bounded by the size of the
initial defects. The insertion of one wave, with all bounds, is [`insert`](Proof/Insert.lean#L1679), and
[`advance`](Proof/Zone.lean#L1724) carries the bounds of a stage through one insertion.

*What stays local.* The increment of temperature is the wave times the mask, so the temperature of every
stage vanishes for labels of norm greater than one ([`Core`](Proof/Sym.lean#L1050),
[`more`](Proof/Sym.lean#L1100)). The corrections $Z$ are not compactly supported. This is why the theorem
gives a compactly supported temperature and a velocity in $L^2$ only.

*Symmetry.* The class of fields with $u,v,\theta$ odd and $p$ even under $x\mapsto-x$ is invariant under the
equations. Each insertion and each correction is carried out in this class
([`rounds_odd`](Proof/Sym.lean#L904)), so the central label does not move
([`stationary`](Proof/Fixed.lean#L142)).

### 7. Why the limit is smooth before the terminal time

Every wave changes the solution on the whole time interval, so no time before $S_\ast$ is affected by only
finitely many stages. The limit exists because the increments are summable. For each time $U<S_\ast$ and
each fixed list of spatial derivatives, the increment from stage $i$ to stage $i+1$ of the displacement,
the velocity, the acceleration and the temperature is, for all large $i$, at most $2^{-i}$ on $[0,U]$, both
uniformly on the plane and in $L^2$ ([`decay`](Proof/Frost.lean#L334)). The index from which this holds
depends on $U$ and on the number of derivatives; only the estimate without derivatives is uniform up to
$S_\ast$ ([`decay_closed`](Proof/Balance.lean#L520)), which is the source of the uniform bounds of clause 3.

Two things make this possible. First, on $[0,U]$ a late wave is smaller than every power of its own
frequency, by the exponential factor of step 2, so a fixed number of derivatives costs nothing in the end.
Second, this smallness has to pass through the correction of step 6, which is not local in time since it
solves a problem with two endpoints. For this the proof separates a fixed number of the most recent phases
and works in classes of fields of the form "lift of an older field, plus terms carrying a small weight in
time, plus an error of arbitrarily negative order" ([`Order`](Proof/Extent.lean#L607),
[`Approx`](Proof/Extent.lean#L809), [`raised`](Proof/Extent.lean#L1591)). The projected inverse preserves
these classes ([`factorization`](Proof/SplitJacobi.lean#L806), [`preserves`](Proof/Phase.lean#L977)), so
does the Newton iteration ([`round`](Proof/IteratePhase.lean#L774)), and an induction on the number of
separated phases closes the argument ([`Master`](Proof/Stack.lean#L720),
[`next`](Proof/Stack.lean#L1500), [`control`](Proof/Frost.lean#L97)).

The limit is then smooth in the label ([`series_smooth`](Proof/Frost.lean#L777),
[`limit`](Proof/Frost.lean#L506)) and exact: $\det F=1$ by pointwise convergence of first derivatives, and
the momentum condition because the complement of `free` is closed
([`exactPath`](Proof/Balance.lean#L401)).

Smoothness in time is not obtained from convergence; only two time derivatives of the displacement are
controlled for the stages. Differentiating $\det F=1$ twice in time shows that
$(\mathrm{adj}F)\partial_t^2X$ plus a quadratic expression in $\partial_tX$ is divergence free. Together
with the momentum condition this determines the acceleration as a smooth function of $F$, $\partial_tX$
and $\Theta$, through the inverse of a coercive operator ([`accel_eq`](Proof/Mass.lean#L491)). An
induction on the order then gives joint smoothness in time and label on $0<t<S_\ast$
([`derivative`](Proof/Temporal.lean#L465), [`all_levels`](Proof/Mass.lean#L560),
[`jointly`](Proof/Mass.lean#L584)).

### 8. Back to physical coordinates

*The particle map is a global diffeomorphism.* For each time $y\mapsto y+X(t,y)$ is smooth, has Jacobian
determinant one and moves each point by a bounded amount. It is therefore a proper local diffeomorphism of
the plane, hence a covering, hence a bijection ([`global_inverse`](Proof/Atlas.lean#L62),
[`bij`](Proof/Atlas.lean#L491)). Its inverse is jointly smooth in time and space.

*The pressure.* The field $F^{\mathsf T}(\partial_t^2X-\Theta e_2)$ is smooth and lies in the closure of
gradients, so it is curl free ([`form_cross`](Proof/Eulerian.lean#L205)). Integrating it along segments from
the origin gives a potential, jointly smooth in $(t,y)$ ([`potential`](Proof/Eulerian.lean#L259)). Minus
this potential, read at the label of $x$, is the pressure, and
[`pressure_grad`](Proof/Eulerian.lean#L318) computes its gradient. The four equations follow at every point
([`equations`](Proof/Eulerian.lean#L381)); incompressibility is the time derivative of $\det F=1$.

*Integrability.* Since the Jacobian is one, integrals over $x$ equal integrals over labels
([`changeVariables`](Proof/Stored.lean#L388)). A space-time derivative in $(t,x)$ is a combination of
derivatives in $(t,y)$ with coefficients built from $F$ and $\partial_tX$ and their derivatives, which are
bounded on the plane at each time before $S_\ast$. Hence at each such time all space-time derivatives of
$u,v,\theta$ are square integrable ([`all_energy`](Proof/Stored.lean#L554)) and are smooth
curves in $L^2$ ([`space`](Proof/Sobolev.lean#L572), [`five`](Proof/Sobolev.lean#L836)). The same holds for
$\nabla p$, which in labels is minus the force. No bound on $p$ itself is claimed.

*Support and conservation.* The temperature vanishes for labels of norm greater than one and the
displacement is bounded uniformly in time, which gives the radius $R$
([`confinement`](Proof/Fixed.lean#L319)). The energy identity and the conservation of
$\int\varphi(\theta)$ are proved in labels ([`energy`](Proof/Conservation.lean#L303),
[`distribution`](Proof/Conservation.lean#L311)).

*Time zero.* The construction gives a solution on $0<t<S_\ast$. The system does not depend on time
explicitly, so the solution may be shifted by $a=\tau_1/2$ ([`offset`](Proof/Impact.lean#L198),
[`lifespan`](Proof/Impact.lean#L201), [`flow`](Proof/Impact.lean#L205)). Time zero of the theorem is thus an
interior time of the construction, at which all waves are already present, and the solution is smooth on
both sides of it.

### 9. From peaks to limits

At its own return time $\tau_j$ stage $j$ has $-\partial_2\theta\ge G_j/2$ at the central label. Later
insertions change this by a summable amount ([`persistent`](Proof/Steps.lean#L614),
[`peak_growth`](Proof/Steps.lean#L630)). This gives unboundedness along the sequence $\tau_j$ only. Three
further arguments give the limits through all times.

*Temperature gradient.* The lower bound $G_j/2$ holds on the whole interval $[\tau_j,s_j]$, by the dominance
condition of step 1 ([`on_band`](Proof/Lasting.lean#L127)). A later wave adds to $-\partial_2\theta$ at the
centre a term which is small before $\tau+1/g$ and has a favourable sign afterwards, because the vertical
component of its covector is negative there ([`preserve`](Proof/Lasting.lean#L103)). Hence
$-\partial_2\theta\ge G_j/2-2$ for all $t$ in $[\tau_j,S_\ast)$, for the limit
([`persistent`](Proof/Lasting.lean#L181), [`blows_up`](Proof/Lasting.lean#L223)).

*The weight $(T-t)^2$.* On stage $k$ the distance to the terminal time is of the order of
$1/(\delta_kg_k)$. Just before the return $\tau_{j+1}$ the old bound $G_j/2$ is too small compared with the
new distance. But in the window $\delta_jg_j(\tau_{j+1}-t)\le10^{-4}$ the new wave already contributes
$G_{j+1}/64$ ([`before_return`](Proof/Rate.lean#L282)). Outside the window the old bound is used. In both
cases ([`between`](Proof/Rate.lean#L409)) there is $k\ge j$ with

$$
-\partial_2\theta\ge\frac{G_k}{64}-2,\qquad \delta_kg_k(S_\ast-t)\ge10^{-4},
$$

so that $(S_\ast-t)^2(-\partial_2\theta)\ge10^{-8}/(64\delta_k^2)-2S_\ast^2$, which tends to infinity
because $\delta_k\to0$ ([`superquadratic`](Proof/Rate.lean#L477)). Since $1/\delta_k$ is only a power of
$\log g_k$, the margin over $(T-t)^{-2}$ is a power of $\log(1/(T-t))$.

*Velocity gradient.* The velocity gradient at the centre is, up to a bounded error, the old shear plus the
rank-one term $\eta A\lvert k\rvert^{-2}k^\perp\otimes k$ of the current wave, and $A$ changes sign, so
neither the vorticity nor this term alone is large at all times. The proof tests the first row of the
gradient against the vector $\delta k^\perp$ ([`probe`](Proof/Vortex.lean#L341)). This annihilates the
rank-one term for every value of $A$ ([`tangent`](Proof/Vortex.lean#L372)) and leaves a lower bound from
the old shear,

$$
\delta_n^2g_n\le100\bigl(\Vert D_xu(t,0)\Vert+1\bigr)\qquad(\tau_n+1/g_n\le t\le\tau_{n+1}+1/g_{n+1})
$$

([`matrix_lower`](Proof/Vortex.lean#L468)). The separation of scales gives $\delta_n^2g_n\to\infty$, hence
the third limit ([`gradient_grows`](Proof/Vortex.lean#L502),
[`velocity_blowup`](Proof/Vortex.lean#L515)). The same file proves the oscillation statements: at the
returns the vorticity is very negative while $(T-t)\Vert D_xu\Vert\to0$
([`negative_sequence`](Proof/Vortex.lean#L872), [`quiet_events`](Proof/Vortex.lean#L956)); shortly before
each return there is an interval of large positive vorticity
([`positive_sequence`](Proof/Vortex.lean#L912), [`strong_pulses`](Proof/Vortex.lean#L992)); and these
intervals make the vorticity non-integrable in time ([`infinite_vorticity`](Proof/Vortex.lean#L1006)).

### 10. Why the solution cannot be continued

*Locally.* A function which is $C^1$ at $(T,0)$ has a bounded derivative near that point. If it agrees with
$\theta$ for $t<T$, this contradicts the first limit ([`local_obstruction`](Proof/Impact.lean#L332)).

*In Sobolev norms.* An elementary trace inequality bounds $\lvert\partial_if(t,0)\rvert^2$ by
$16S_m(f,t)$ for $m\ge3$ ([`trace`](Proof/Breakdown.lean#L167)). The limits of clause 5 then give clause 6
([`breakdown`](Proof/Breakdown.lean#L227)); the weight $(T-t)^4$ is the square of $(T-t)^2$.

*Uniqueness.* Let $(U,V,\Theta,P)$ be in the class `Regular b` with the same data, and let $0\le b'\le b$ with
$b'<T$. The difference with the constructed solution satisfies an energy inequality on $[0,b']$ in which only
the gradient bound of the
constructed solution enters ([`GradBound`](Proof/CompareFlow.lean#L226),
[`drive`](Proof/CompareFlow.lean#L675)). The pressure terms vanish because a square integrable divergence
free field is orthogonal to gradients; this is proved for a pressure which is merely $C^1$, without decay,
by truncation ([`orthogonal`](Proof/Pairing.lean#L423)), and it is applied to the pressure integrated in
time ([`work`](Proof/Power.lean#L467)). The difference is therefore zero
([`unique`](Proof/CompareFlow.lean#L752), [`same_flow`](Proof/RegularFlow.lean#L293)). Finite energy of the
competitor is essential here. For a smooth path $X(t)$ in the plane with $X(0)=\dot X(0)=0$, the fields
$u(t,x-X(t))+\dot X(t)$, $\theta(t,x-X(t))$ and $p(t,x-X(t))-\ddot X(t)\cdot x$ solve the same system with the
same data. If $X$ is not zero, they are excluded only because their velocity is not square integrable.

*Maximal time.* A competitor which is regular on every $[0,b]$ with $b<T$ agrees with $\theta$ before $T$,
so by the local obstruction its temperature is not $C^1$ at $(T,0)$
([`maximal`](Proof/RegularFlow.lean#L303)); a competitor in `Regular b` with $b\ge T$ would be $C^1$ there,
so $b<T$ ([`short`](Proof/RegularFlow.lean#L314)). The class `ClassicalH2` is reduced to `Regular` on
compact intervals by an elementary embedding ([`same_sobolev`](Proof/Embedding.lean#L378)). The
constructed solution belongs to `ClassicalH2 T` ([`our_solution`](Proof/Embedding.lean#L425)) and to
`Regular b` for every $b<T$ ([`regular_flow`](Proof/RegularFlow.lean#L283)).

### 11. Assembling the statements

[`finite_time_blowup`](Proof/Solution.lean#L164) collects the clauses for the one solution
[`flow`](Proof/Impact.lean#L205). For the Euclidean form, [`coords`](Proof/VectorBase.lean#L60) is the
linear, measure preserving identification of the Euclidean plane with `ℝ × ℝ`. The equations are translated
by [`divergence`](Proof/VectorEquations.lean#L79), [`momentum`](Proof/VectorEquations.lean#L92) and
[`transport`](Proof/VectorEquations.lean#L112). The limits transfer because

$$
-\partial_y\theta(t,0)\le\Vert\nabla\Theta(0,t)\Vert,\qquad
\max_{i,j}\lvert\partial_ju_i(t,0)\rvert\le\Vert D_xU(0,t)\Vert
$$

([`scalar_norm`](Proof/VectorEquations.lean#L122), [`vel_norm`](Proof/VectorEquations.lean#L135)).
Integrability of every order, compact support and the non-extension clause are transferred by
[`read_orders`](Proof/VectorSmooth.lean#L68), [`vel_orders`](Proof/VectorSmooth.lean#L91),
[`confined`](Proof/VectorSmooth.lean#L130) and [`obstruction`](Proof/VectorSmooth.lean#L145). The result is
[`euclidean_blowup`](Proof/VectorMain.lean#L57), of which `unforced_blowup` and `pdeAtlas_blowup` are
restatements.

## How the library is organized

The library is every module of this folder, like the other libraries of the repository. [Solution.lean](Solution.lean) and
[Atlas.lean](Atlas.lean) state the two corollaries, and [Proof/Overview.lean](Proof/Overview.lean) imports every module of the
proof. The folder `Proof/` has 173 modules. Their imports form an almost linear
chain, in the following layers.

| Layer | Modules | Content |
| --- | --- | --- |
| Statement | `Problem` | The proposition `Cauchy.FiniteTimeBlowup`. Imports Mathlib only. |
| Local model | `Covector*`, `Riccati`, `Barriers`, `Return`, `Inlet`, `Gain`, `Turn`, `ReturnPressure`, `Compare`, `Trajectory*`, `LocalShear`, `Incident*`, `Window*`, `Post*` | Ordinary differential equations at the central label: the covector, the amplitudes, the return, the pressure sign, the shear after the return. |
| Analysis toolkit | `Gevrey*`, `Radii`, `Span`, `Poincare`, `Dual`, `Hilbert`, `Projection`, `Fiber`, `Continuation`, `Time`, `TimeSlope`, `Primitive`, `Dirichlet` | Gevrey norms, $L^2$ of the plane, point values from Hilbert-space bounds, the method of continuity, paths in time. |
| Linear theory | `Jacobi*` (not `Jacobian`), `Leray`, `Field`, `Scalar*` | The two-endpoint inverse on Hilbert spaces and on families of planes; the weighted scalar inverse for the amplitude equation. |
| One insertion | `Displacement`, `Newton`, `EndpointPlane`, `Footprint`, `Angle`, `Dense`, `Insert`, `Tone`, `Euler`, `Zone`, `Transit`, `Trim`, `Canvas` | Material calculus, the Newton iteration and its limit, localized waves, the insertion theorem, recovery of the hypotheses, the first wave from rest, the cutoff. |
| Iteration | `Scales`, `Choice`, `Sym`, `Steps` | The ladder of scales, simultaneous admissibility, odd symmetry and support, the infinite sequence of stages. |
| Limit | `Extent`, `SplitJacobi`, `Phase`, `IteratePhase`, `Stack`, `Frost`, `Balance`, `Temporal`, `Mass` | Classes of fields with separated recent phases, summable increments, the exact limit, regularity in time. |
| Physical coordinates | `Atlas`, `Eulerian`, `Stored`, `Impact`, `Result` | The global inverse of the particle map, the pressure, the equations, integrability, the shift of time, the local obstruction. |
| Rates | `Lasting`, `Rate`, `Fixed`, `Vortex`, `Origin` | The limits through all times, the stationary origin and confinement, the oscillation of the vorticity. |
| Uniqueness and Sobolev norms | `Pairing`, `Power`, `CompareFlow`, `RegularFlow`, `Maximal`, `Sobolev`, `Embedding`, `Breakdown`, `Conservation` | The energy comparison, the maximal time, smooth curves in $L^2$, the class `ClassicalH2`, divergence of $H^m$ norms, conservation laws. |
| Statements | `Solution`, `VectorBase`, `VectorEquations`, `VectorSmooth`, `VectorMain` | `finite_time_blowup` and its Euclidean form. |

Some remarks on what is and is not used.

* The dependency closure of [Proof/VectorMain.lean](Proof/VectorMain.lean) has 139 modules. It contains the
  closure of [Proof/Solution.lean](Proof/Solution.lean). Within `Proof/`, the three theorems of this README
  depend on these modules only. Some of these modules take general lemmas from PDEAtlas, for example the
  method of continuity, and `pdeAtlas_blowup` also uses its Boussinesq model.
* The remaining 34 modules are reachable only through [Proof/Overview.lean](Proof/Overview.lean), which is
  one of them: `Acceleration`, `Bounds`, `Bump`, `Chart`, `Curvature`, `Determinant`, `Dilation`, `Energy`,
  `Error`, `Gauge`, `Iteration`, `Jacobian`, `Lagrange`, `Layer`, `Localization`, `Material`, `Orthogonal`,
  `Overview`, `Physical`, `Piola`, `Pressure`, `Profile`, `Repair`, `Rescaled`, `Residual`, `Root`, `Scale`,
  `Seed`, `Series`, `Split`, `Stability`, `Straight`, `StraightPressure`, `Velocity`. They are supplementary.
  Most are earlier or independent studies of the localization. `Dilation` and `Rescaled` prove a further
  corollary, [`prescribed_blowup`](Proof/Rescaled.lean#L119): by scaling, the singular time can be prescribed
  and the amplitudes made small (companion p. 86).
* The modules `Slow`, `Uniform`, `Fourth`, `Modulation`, `Commute`, `Transport`, `Jets`, `Fatou`, `System`
  and `Limit` are in the closure because `Frost` imports `Limit`. The main proof uses from them the record of
  Eulerian fields, the equations on a strip and a lemma on smooth limits
  ([`smooth_limit`](Proof/Jets.lean#L118)). [`Cascade`](Proof/Limit.lean#L83) in `Limit` is a conditional
  framework for a limit of Eulerian stages. It is never instantiated; the limit of this proof is the
  material one of step 7.
* The Newton iteration of the main proof is [`endpoint`](Proof/Dense.lean#L1007) in `Dense`, whose cost is
  linear in the norm of the embedding $\iota$. An earlier variant with a quadratic cost,
  [`Initial`](Proof/Newton.lean#L1661) with its [`endpoint`](Proof/EndpointPlane.lean#L721), remains in
  `Newton` and `EndpointPlane`. It is not instantiated and the main theorems do not use it.
* The dependency closure of [Proof/Canvas.lean](Proof/Canvas.lean) has 91 modules: the local model, the
  toolkit, the linear theory and one insertion. It is self-contained and does not depend on the choice of
  scales or on anything after it.

The library is built with the standard options of the repository (no automatically bound implicit
variables, the Mathlib linters, warnings as errors), with two exemptions for style, the whitespace and
file-length linters, because the modules keep the layout of the original development, and with a larger
heartbeat limit. Every module has a module docstring, and every public declaration and structure field has
a docstring.

## Building and checking

From the root of the repository, with the committed toolchain and manifest:

```sh
lake exe cache get
lake build BoussinesqWholePlane
lake build +ComparatorChallenges.BoussinesqWholePlane
lake build +ComparatorChallenges.BoussinesqWholePlaneCauchy
```

The first command downloads the compiled Mathlib. The second checks every proof of the library in Lean's
kernel. The other two elaborate the two
statement files, which import Mathlib only and end with the placeholder proof that Comparator's format
requires. The library does not import them.

Comparator checks that the library proves exactly the theorems of a statement file, with the same
definitions and no axioms beyond the three standard ones. Follow the
[sandbox instructions](../ComparatorChallenges/README.md). For each command below use a separate
fresh checkout of this revision with `bwrap` available. Run `lake exe cache get` there first.
Do the ordinary builds above in a different checkout so neither proof is already compiled.

```sh
lake comparator --config ComparatorChallenges/BoussinesqWholePlane.json
lake comparator --config ComparatorChallenges/BoussinesqWholePlaneCauchy.json
```

To see the axioms, put the following in a new file and run `lake env lean` on it.

```lean
import BoussinesqWholePlane

#print axioms BoussinesqWholePlane.finite_time_blowup
#print axioms BoussinesqWholePlane.unforced_blowup
#print axioms BoussinesqWholePlane.pdeAtlas_blowup
```

The expected answer for each is `propext`, `Classical.choice` and `Quot.sound`. The proof uses classical
choice, in particular to define the sequence of stages. It uses no `native_decide` and no numerical
certificate.

## Review status, credits and licence

* **Authorship.** The construction, the Lean proof and the proof companion were written by an AI system,
  OpenAI Codex, under the direction of the contributor
  ([aravindkarthigeyan](https://github.com/aravindkarthigeyan)), as was the port to the toolchain of this
  repository. Anthropic's Claude then wrote the docstrings and this README, edited the code for style,
  replaced proofs and definitions that repeated Mathlib, PDEAtlas or another module by calls to them,
  removed one duplicate lemma without changing any other statement, generated the statement file
  BoussinesqWholePlaneCauchy from `Proof/Problem.lean`, and prepared a second-model review. The model that reviewed the library therefore also edited it. See also [AI_USAGE.md](../AI_USAGE.md).
* **Review.** The mathematical argument has not been peer reviewed, and no independent human review is
  claimed. The second-model review read the statements, the differences from the companion and parts of the
  construction; it did not read every proof, and it is not a substitute for a human reader.
* **What the checks mean.** Lean's kernel checks that the proofs prove the statements. It does not check
  that the statements say what is intended. Readers should compare [Proof/Problem.lean](Proof/Problem.lean)
  and the two statement files with the first two sections of this README.
* **Credit.** The mechanism of successive accelerating shears is due to Xi Chen, Hedong Hou and Haoling
  Xiang, [hexagon:2611.00792v1](https://hexagonmath.org/abs/2611.00792). The Euclidean and PDEAtlas
  statements use the conventions of the Boussinesq model of
  [PDEAtlas](https://github.com/lean-dojo/PDEAtlas).
* **Licence.** This contribution is available under the [Apache License 2.0](../LICENSE).
  See [NOTICE](../NOTICE) for its source and credits.

## Where to read more

* The [proof companion](https://github.com/aravindkarthigeyan/boussinesq-whole-plane/blob/e2a9024860140d24622c9a0598fb8f8f41c906dd/output/pdf/Whole-plane-Boussinesq.pdf)
  (89 pages) gives the argument with all constants. The table below maps its pages to this library.
* The [original page index](https://github.com/aravindkarthigeyan/boussinesq-whole-plane/blob/e2a9024860140d24622c9a0598fb8f8f41c906dd/notes/09-ProofMap.md)
  lists several declarations for each page, with the old file names.
* [Proof/Overview.lean](Proof/Overview.lean) lists further public statements, among them
  [`fixed_origin_blowup`](Proof/Origin.lean#L107), [`no_global_solution`](Proof/Maximal.lean#L176) and
  [`unique_sobolev_blowup`](Proof/Embedding.lean#L465), which state parts of the scalar theorem without
  auxiliary definitions.
* The paper of Chen, Hou and Xiang cited above, for the periodic construction.

## Companion page guide

Each row gives one declaration of this library for the indicated page of the proof companion. The second
column is the title of the section on that page. The link text is the module and the short name of the
declaration. For a short review, start with pp. 4, 53, 65–71, 75–78 and 85.

Some pages introduce an object and do not prove a statement. Their rows point at a definition or a
structure: pp. 6, 9, 12, 13, 31, 36, 43, 51, 54, 55 and 56. The row for p. 8 points at the definition of
the sequence of stages, and the rows for pp. 46 and 63 point at definitions that carry proofs. Two rows need a comment.

* Page 5 has two subsections. The row points at the theorem that contains the oscillation statement of
  §1.2. The comparison classes of §1.1 are the definitions [`Regular`](Proof/Problem.lean#L230),
  [`ClassicalH2`](Proof/Problem.lean#L250) and [`Maximal`](Proof/Problem.lean#L277).
* Page 43 constructs a cutoff and a slope. The row points at the structure `Canvas`, whose field `mask`
  provides the cutoff at every stage. The slope is [`profile`](Proof/Canvas.lean#L558). That the temperature
  stays supported in a fixed square of labels is the field `compact` of [`Core`](Proof/Sym.lean#L1050), and for
  the final solution it is [`confinement`](Proof/Fixed.lean#L319).

<details>
<summary>Lean entry points for pp. 4–86</summary>

| Page | Argument | File and declaration |
| ---: | --- | --- |
| 4 | The singular solution | [`Solution` · `finite_time_blowup`](Proof/Solution.lean#L164) |
| 5 | Which solutions are compared? / An oscillatory velocity gradient | [`Origin` · `fixed_origin_blowup`](Proof/Origin.lean#L107) |
| 6 | A local model | [`Transit` · `target`](Proof/Transit.lean#L481) |
| 7 | An incident oscillation | [`IncidentReturn` · `occurrence`](Proof/IncidentReturn.lean#L92) |
| 8 | From one return to infinitely many | [`Steps` · `run`](Proof/Steps.lean#L444) |
| 9 | The material equations | [`Displacement` · `area`](Proof/Displacement.lean#L93) |
| 10 | Removing pressure in the whole-plane Hilbert space | [`Leray` · `divergence_H`](Proof/Leray.lean#L299) |
| 11 | Why the linearization has a useful sign | [`Leray` · `pressure_op`](Proof/Leray.lean#L1488) |
| 12 | A family of physical planes | [`Fiber` · `Repeats`](Proof/Fiber.lean#L1391) |
| 13 | Two estimates for the same field | [`Leray` · `Energy`](Proof/Leray.lean#L1061) |
| 14 | How a Hilbert-space solution gives point values | [`Fiber` · `point_exists`](Proof/Fiber.lean#L497) |
| 15 | A bound independent of the physical frequency | [`Fiber` · `jet_bound`](Proof/Fiber.lean#L1574) |
| 16 | Localized coefficients and averaging in an angle | [`Angle` · `mean`](Proof/Angle.lean#L769) |
| 17 | The Hilbert-space estimate | [`JacobiStrong` · `strong`](Proof/JacobiStrong.lean#L96) |
| 18 | Coercivity and surjectivity | [`JacobiOperator` · `unit_operator`](Proof/JacobiOperator.lean#L138) |
| 19 | Uniform parameter derivatives | [`JacobiGevrey` · `gevrey_jacobi`](Proof/JacobiGevrey.lean#L85) |
| 20 | Solving on each plane and matching the translates | [`Field` · `solve`](Proof/Field.lean#L939) |
| 21 | What is corrected at the two endpoints? | [`Displacement` · `repair_area`](Proof/Displacement.lean#L521) |
| 22 | Keeping the inverse available | [`Newton` · `prepare`](Proof/Newton.lean#L1529) |
| 23 | Counting the derivative loss | [`Dense` · `dense_jet`](Proof/Dense.lean#L401) |
| 24 | The infinite correction and its remainder | [`EndpointPlane` · `limit`](Proof/EndpointPlane.lean#L596) |
| 25 | A covector on the entire time interval | [`Footprint` · `coupled_initial`](Proof/Footprint.lean#L1105) |
| 26 | The one-sided comparison | [`Compare` · `positive`](Proof/Compare.lean#L151) |
| 27 | An inverse that retains small early values | [`ScalarBoundary` · `endpoints`](Proof/ScalarBoundary.lean#L106) |
| 28 | Bounding the endpoint adjustment | [`ScalarControl` · `wellposed`](Proof/ScalarControl.lean#L121) |
| 29 | Derivatives with a weight frozen at one label | [`ScalarGevrey` · `scalar_gevrey`](Proof/ScalarGevrey.lean#L88) |
| 30 | From the scalar inverse to a vector displacement | [`Euler` · `principal`](Proof/Euler.lean#L588) |
| 31 | Canceling the first-order flux and pressure | [`Insert` · `areaLaw`](Proof/Insert.lean#L219) |
| 32 | Verifying the exact residuals | [`Insert` · `trial`](Proof/Insert.lean#L679) |
| 33 | The principal physical gradients | [`Euler` · `deformation`](Proof/Euler.lean#L1197) |
| 34 | A quantitative insertion theorem | [`Insert` · `star`](Proof/Insert.lean#L1361) |
| 35 | Making the frequency choice | [`Insert` · `insert`](Proof/Insert.lean#L1679) |
| 36 | Rescaling a wave with a past history | [`Transit` · `Passage`](Proof/Transit.lean#L512) |
| 37 | Controlling the covector without exponential loss | [`CovectorStability` · `stable`](Proof/CovectorStability.lean#L126) |
| 38 | The gain during the short initial interval | [`Gain` · `gain`](Proof/Gain.lean#L128) |
| 39 | The ratio follows a cubic until the return | [`Return` · `unique_return`](Proof/Return.lean#L128) |
| 40 | The pressure sign through the entire late interval | [`CovectorSign` · `sign`](Proof/CovectorSign.lean#L135) |
| 41 | The new inclination and normalization | [`Transit` · `next`](Proof/Transit.lean#L855) |
| 42 | A small neighborhood in all variables | [`Zone` · `zone`](Proof/Zone.lean#L846) |
| 43 | A compact cutoff and an almost nonnegative slope | [`Canvas` · `Canvas`](Proof/Canvas.lean#L749) |
| 44 | Uniform costs after the correction | [`Zone` · `advance`](Proof/Zone.lean#L1724) |
| 45 | Recovering bounds for the next solution | [`Zone` · `recover`](Proof/Zone.lean#L1346) |
| 46 | How the returned wave becomes the next shear | [`Transit` · `returned`](Proof/Transit.lean#L1209) |
| 47 | Closing the central estimates and starting from rest | [`Trim` · `launch`](Proof/Trim.lean#L892) |
| 48 | Parity and a stationary material label | [`Sym` · `rounds_odd`](Proof/Sym.lean#L904) |
| 49 | Uniform estimates with a moving index | [`Choice` · `factor_wins`](Proof/Choice.lean#L633) |
| 50 | Stage bounds | [`Choice` · `budget`](Proof/Choice.lean#L589) |
| 51 | Widths and coefficients | [`Choice` · `Ticket`](Proof/Choice.lean#L413) |
| 52 | Wavelength versus correction cost | [`Choice` · `repeat_ready`](Proof/Choice.lean#L849) |
| 53 | From estimates to an actual sequence | [`Choice` · `ready`](Proof/Choice.lean#L939) |
| 54 | The obstacle for high derivatives | [`Extent` · `Order`](Proof/Extent.lean#L607) |
| 55 | Local terms with a time weight | [`Extent` · `Approx`](Proof/Extent.lean#L809) |
| 56 | Closure, time restrictions and nested supports | [`Stack` · `Master`](Proof/Stack.lean#L720) |
| 57 | A derivative estimate that survives new angles | [`Extent` · `raised`](Proof/Extent.lean#L1591) |
| 58 | The two equations that can be solved separately | [`Phase` · `solve_side`](Proof/Phase.lean#L715) |
| 59 | The exact factorization | [`SplitJacobi` · `factorization`](Proof/SplitJacobi.lean#L806) |
| 60 | Correcting the divergence exactly | [`SplitJacobi` · `remedy_eq`](Proof/SplitJacobi.lean#L1493) |
| 61 | An inverse for the entire approximation class | [`Phase` · `preserves`](Proof/Phase.lean#L977) |
| 62 | The same approximation survives Newton correction | [`IteratePhase` · `round`](Proof/IteratePhase.lean#L774) |
| 63 | Why the induction on the number of angles closes | [`Stack` · `next`](Proof/Stack.lean#L1500) |
| 64 | Summable estimates for every fixed spatial order | [`Frost` · `decay`](Proof/Frost.lean#L334) |
| 65 | Taking the limit on the actual material plane | [`Frost` · `series_smooth`](Proof/Frost.lean#L777) |
| 66 | The material equations survive | [`Balance` · `exactPath`](Proof/Balance.lean#L401) |
| 67 | Acceleration from a coercive operator | [`Mass` · `accel_eq`](Proof/Mass.lean#L491) |
| 68 | An induction on time regularity | [`Mass` · `jointly`](Proof/Mass.lean#L584) |
| 69 | Why the inverse is global | [`Atlas` · `global_inverse`](Proof/Atlas.lean#L62) |
| 70 | Recovering the gradient and its potential | [`Eulerian` · `pressure_grad`](Proof/Eulerian.lean#L318) |
| 71 | The equations, confinement and the initial slice | [`Eulerian` · `equations`](Proof/Eulerian.lean#L381) |
| 72 | All spatial derivatives are square integrable | [`Stored` · `all_energy`](Proof/Stored.lean#L554) |
| 73 | Smooth time curves with values in physical L² | [`Sobolev` · `space`](Proof/Sobolev.lean#L572) |
| 74 | Energy and the distribution of temperature | [`Conservation` · `energy`](Proof/Conservation.lean#L303) |
| 75 | Persistence of each large temperature gradient | [`Lasting` · `persistent`](Proof/Lasting.lean#L181) |
| 76 | A lower bound just before a return | [`Rate` · `before_return`](Proof/Rate.lean#L282) |
| 77 | The superquadratic rate | [`Rate` · `superquadratic`](Proof/Rate.lean#L477) |
| 78 | A transverse component of the velocity gradient | [`Vortex` · `velocity_blowup`](Proof/Vortex.lean#L515) |
| 79 | An interval of large positive vorticity | [`Vortex` · `strong_pulses`](Proof/Vortex.lean#L992) |
| 80 | A two-dimensional orthogonality lemma | [`Pairing` · `orthogonal`](Proof/Pairing.lean#L423) |
| 81 | A damped difference | [`CompareFlow` · `drive`](Proof/CompareFlow.lean#L675) |
| 82 | Time integration removes pressure from the comparison | [`CompareFlow` · `unique`](Proof/CompareFlow.lean#L752) |
| 83 | The Sobolev comparison and maximal time | [`RegularFlow` · `maximal`](Proof/RegularFlow.lean#L303) |
| 84 | Divergence of higher Sobolev norms | [`Breakdown` · `breakdown`](Proof/Breakdown.lean#L227) |
| 85 | The vector formulation on the Euclidean plane | [`VectorMain` · `euclidean_blowup`](Proof/VectorMain.lean#L57) |
| 86 | A prescribed time and small amplitudes | [`Rescaled` · `prescribed_blowup`](Proof/Rescaled.lean#L119) |

</details>
