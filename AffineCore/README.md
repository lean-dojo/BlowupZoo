# Level 5: Forced Boussinesq from an explicit datum

At level 4.5 the transported field $\theta$ of the Hou–Luo model stood for the temperature of the Boussinesq system in a half-plane, seen only at the wall. Here we keep the whole plane and let a force act on the fluid. The planar Boussinesq system couples a temperature $\theta$, a velocity $u$ and a pressure $p$,

$$
\partial_t\theta+(u\cdot\nabla)\theta=f_\theta,\qquad\partial_tu+(u\cdot\nabla)u+\nabla p=\theta e_2+f_u,\qquad\mathrm{div}\thinspace u=0,
$$

where $e_2$ is the vertical unit vector, the direction in which the buoyancy acts, and $(f_\theta,f_u)$ are forces.

The theorem of Alpöge and Buckmaster starts from an explicit temperature and a fluid at rest. It gives smooth forces and a smooth solution whose temperature stays bounded while its gradient becomes infinite at a finite time. Chae and Nam showed that the maximum norm of the temperature gradient controls the breakdown of smooth solutions ([Proc. Roy. Soc. Edinburgh Sect. A 127 (1997)](https://doi.org/10.1017/S0308210500026810)), and this is the norm that becomes unbounded here. The forces are part of the construction: the theorem gives some smooth forces, it does not take a given force.

The proof is analytic. It builds the solution as a tower of layers of growing frequency, and near the origin each layer, added to the ones before it, solves the equations exactly. Alpöge and Buckmaster announced the result together with its Lean proof, so the formal argument here is the authors' own. And every constant that has to be large or small enough appears in Lean as a letter with a list of conditions that the proof shows can be met.

## What we prove

The comparator statement, [`forced_boussinesq_affine_core_blowup`](../ComparatorChallenges/AffineCore.lean), takes a real number $A_0\geq1$ and a cutoff $\chi_0$ on $\mathbb{R}^2$ that is smooth, compactly supported, radial and equal to $1$ on the open ball of radius $2$ about the origin. The values of $\chi_0$ need not lie in $[0,1]$. It establishes a time $T>0$, fields $\theta$, $u$, $p$ and forces $f_\theta$, $f_u$ on $[0,T)\times\mathbb{R}^2$ with the following properties, where every time $t$ is in $[0,T)$ and $\omega=\mathrm{curl}\thinspace u$ is the vorticity:

- **Classical solution.** $\theta$, $u$ and $p$ are $C^\infty$ on $[0,T)\times\mathbb{R}^2$. The velocity is divergence-free at every point, $u(t)$ and $\theta(t)$ are square-integrable, and the two equations above hold at every point, with the time derivative from the right at $t=0$.
- **The datum.** With $N_0=\lceil\sqrt{A_0}/2\rceil$,

  $$
  \theta(0,x)=-\frac{A_0}{N_0}\sin(N_0x_2)\thinspace\chi_0(x),\qquad u(0,x)=0.
  $$

  Both have compact support.

- **Symmetry.** $\theta(t)$, $u(t)$, $f_\theta(t)$ and $f_u(t)$ are odd under $x\mapsto-x$.
- **Smooth forces.** $f_\theta$ and the two components of $f_u$ are $C^\infty$ on $[0,T)\times\mathbb{R}^2$, and every derivative of every order is bounded there.
- **One ball for the supports.** One ball contains, for every $t$, the supports of $\theta(t)$, of the vorticity $\omega(t)$, of $f_\theta(t)$ and of $f_u(t)$.
- **Velocity and pressure.** $u(t)$ is the Biot–Savart velocity of its vorticity, through the logarithmic kernel,

  $$
  u(t,x)=\nabla^\perp\int_{\mathbb{R}^2}\frac{1}{2\pi}\log\lvert x-y\rvert\thinspace\omega(t,y)\thinspace dy,\qquad\nabla^\perp=(-\partial_2,\partial_1),
  $$

  and $p(t,0)=0$.

- **Blowup.** The temperature stays bounded, the supremum of its gradient tends to infinity, and the supremum of the vorticity has limit superior infinity:

  $$
  \sup_{[0,T)\times\mathbb{R}^2}\lvert\theta\rvert<\infty,\qquad\lim_{t\uparrow T}\thinspace\sup_x\lvert\nabla\theta(t,x)\rvert=\infty,\qquad\limsup_{t\uparrow T}\thinspace\sup_x\lvert\omega(t,x)\rvert=\infty.
  $$

- **Uniqueness.** On every $[0,T']$ with $0<T'<T$ the pair $(\theta,u)$ lies in a class of locally Lipschitz pairs with energy and gradients bounded on $[0,T']$ and $u$ divergence-free almost everywhere, which solve the temperature equation almost everywhere and the momentum equation weakly against divergence-free test fields. Every member of that class with the same forces and the same values at $t=0$ equals $(\theta,u)$ on $[0,T']$.

The theorem covers every $A_0\geq1$ and every such cutoff. The statement file imports only Mathlib, and the documentation of its proposition [`AffineCore.External.ForcedBoussinesqBlowup`](../ComparatorChallenges/AffineCore.lean) numbers the clauses 1 to 16. The eight items above group them.

The library proves the theorem in an internal form, [`AffineCore.StaircaseBlowupStatement.proof`](Outline.lean), which also records the times and amplitudes of the stages in a staircase: step times $t_n$ that increase from $t_0=0$ to $T$, and positive heights $h_n$ that grow faster than any geometric sequence, with

$$
\lvert\nabla\theta(t,x)\rvert\geq\frac{h_n}{2}\quad\text{at some point }x,\qquad t_n\leq t<t_{n+1}.
$$

Forgetting the staircase gives `AffineCore.BlowupStatement`, and [`AffineCore.External.ForcedBoussinesqBlowup.proof`](Proofs/External/Blowup.lean) writes it over the statement file's own copies of the kernel, the potential, the Biot–Savart velocity and the datum. [`Solution.lean`](Solution.lean) gives the result its public name.

The theorem for every buoyancy constant $\kappa>0$, [`boussinesq_smooth_force_blowup`](../BoussinesqBlowup/README.md), is a corollary of this one: it takes $A_0=1$ and one cutoff, and rescales the temperature and its force.

## Comparison with the original result

Our starting point is Theorem 1.1 of:

L. Alpöge and T. Buckmaster, *Blowup for the Boussinesq equations with smooth forcing*, manuscript, posted September 2026. [PDF](https://cims.nyu.edu/~tristanb/boussinesq.pdf).

The Lean code in [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) is theirs too, and we moved it onto [SymLean](https://github.com/lean-dojo/SymLean) and [PDEAtlas](https://github.com/lean-dojo/PDEAtlas).

We've compared the two clause by clause, and Lean has nearly all of it, with uniqueness in a larger class than the theorem prints (their Proposition 10.2). What it really leaves out is that $u(t)$ has compact support. In the paper one ball holds $\theta$, $u$ and $\omega$, and in Lean only $\theta$ and $\omega$. A few things aren't written but come back with arguments from the paper itself: the decay of $u$, the uniqueness of the pressure, and forces for all times rather than on $[0,T)$.

Unlike Theorem 1.1, the theorem doesn't ask for $0\leq\chi_0\leq1$, so it covers slightly more data than the paper. That's fine: the paper's construction never uses the range, only that $\chi_0$ is radial, $1$ on the disc of radius $2$, compactly supported and bounded, and the Lean proof is written for any such cutoff.

A few more choices matter when reading the Lean statement. Lean's derivative of a function is $0$ where the function is not differentiable, and the statement asks for smoothness separately. The time derivative is taken within $[0,\infty)$, from the right at $t=0$. The uniqueness class asks for the momentum equation only weakly, against divergence-free test fields, so the pressure does not appear in it. The statement file copies the definitions of the library under the same names and in the same order, so that it elaborates to the same constants with Mathlib as its only import, and the comparator checks that the two statements coincide.

The [statement sheet for level 5](https://lean-dojo.github.io/BlowupZoo/sheets/level-5.pdf) sets out the Lean statements of this theorem and of the theorem for every $\kappa$, clause by clause.

## Exact layers on an affine core

For the method of layers at different scales, [`Outline.lean`](Outline.lean) cites three public papers: D. Córdoba and L. Martínez-Zoroa, [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3) (the incompressible porous media equation with a smooth source); D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, [Adv. Math. 480 (2025), article 110480](https://doi.org/10.1016/j.aim.2025.110480) (the Boussinesq equation with a force of limited regularity); and L. Alpöge, T. Buckmaster and M. P. Coiculescu, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1) (the incompressible porous media equation on the torus, with a force smooth in space and time). Alpöge and Buckmaster credit the organization in layers and the corrections of growing order to the first. They point out that an ansatz by an ordinary differential equation for the growth of a layer is also central to the second, whose localization of the temperature and the stream function they follow, and they draw on the third.

The solution is built in stages. The fluid starts at rest on a sine layering, warm below cold. In a first period, up to time $1$, a force replaces the initial temperature by a profile that is linear near the origin. From then on the base flow is a rigid rotation on a small core, with a linear temperature. Stage $m$ adds a layer of frequency $N_m$, and the frequencies grow from stage to stage.

On the core each layer is a wave. Its temperature and its vorticity are

$$
\Theta\thinspace F(N\langle\zeta,x\rangle)\qquad\text{and}\qquad\Omega\thinspace F'(N\langle\zeta,x\rangle),
$$

for a periodic profile $F$, a wave vector $\zeta$ and two amplitudes $\Theta$ and $\Omega$. The profile $F$ is the identity near zero and the cores are nested. So on the core of a new layer the base and the earlier layers are exactly linear in $x$, and the background of the new layer is affine: a temperature $\langle G,x\rangle$ and a velocity $Dx$ with $\mathrm{tr}\thinspace D=0$. The velocity of the wave is perpendicular to $\zeta$, so the wave does not transport itself. On such a background the wave solves the equations without error when

$$
\zeta'=-D^{T}\zeta,\qquad\Theta'=a\Omega,\qquad\Omega'=b\Theta,
$$

with the coefficients

$$
a=-\frac{\langle\zeta^\perp,G\rangle}{N\lVert\zeta\rVert^2},\qquad b=N\zeta_1,
$$

where $\zeta^\perp$ is $\zeta$ turned by a quarter turn and $\zeta_1$ is its horizontal component. The idea is classical: Craik and Criminale, with a method that goes back to Kelvin, found exact Navier–Stokes solutions in which a spatially periodic disturbance with time-dependent wavenumber lives in a basic flow of spatially uniform strain rate ([Proc. R. Soc. Lond. A 406 (1986)](https://doi.org/10.1098/rspa.1986.0061)). On the core the partial differential equations therefore reduce to an ordinary differential equation for the state of the stage: the rotation angle of the base flow and, for each layer so far, a $2\times2$ matrix that determines its wave vector, and its two amplitudes.

A stage is driven through one control, the rate of the rotation angle of the base flow. While the new layer grows through the instability of the temperature gradient, the control keeps the horizontal part of the wave vector of the previous layer fixed. It is then blended into the control that does the same for the new layer. After that it makes the horizontal part of the wave vector of the new layer follow a prescribed curve, and at the end a kick sets the vorticity amplitude of the new layer to zero while the layer keeps the gradient that it gained. For a small parameter $\varepsilon$ and a large first frequency $N_1$ every stage runs as planned, and the time derivatives of the stage states are bounded by powers of the gauge

$$
\Pi_m=N_{m-1}^4(\log N_m)^{10},
$$

with constants that do not depend on $\varepsilon$ or $N_1$.

Away from the core a layer is not an exact solution. There it is corrected to an order that grows with the stage, so that the force that pays for the error is at most $N_m^{-1/2}$ in $C^k$ for every $k\leq k_m$, where the derivative counts $k_m$ tend to infinity. The forces of all layers then add up to one smooth force. The last step reads the gradient and the vorticity off at the origin and shows that the temperature gradient of the sum is unbounded at the final time. Uniqueness in the Lipschitz class is an energy estimate for the difference of two solutions, in which the pressure does not appear.

Every constant that has to be large or small enough is a letter with a list of conditions, and the proof shows that the conditions can be met.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean), which assembles the proof from six steps. Each step ends in one closing result.

| Step | Main result |
|---|---|
| Design: the definitions of all steps and the choice of the parameters | [`Design.closed`](Design.lean) |
| Skeleton: every stage of the stage equations runs as planned (Lemma S) | [`Skeleton.closed`](Skeleton.lean), [`Statement.proof`](Skeleton/Proofs/StageAnalysis.lean) |
| Gauge: the time derivatives of the stage states in the gauge $\Pi_m$ (Theorem A) | [`Statement.proof`](Gauge/Proofs/TimeRegularity/TimeRegularity.lean), [`Gauge.closed`](Gauge.lean) |
| Cascade: the layers, exact on the core, with small forces | [`CascadeLemmaClosed.proof`](Cascade/Proofs/CascadeLemmaClosed.lean), [`Cascade.closed`](Cascade.lean) |
| Interface: the hypotheses of the cascade from the bounds of the gauge | [`DeliveredHypsStatement.proof`](Interface/Proofs/DeliveredHyps.lean), [`Interface.closed`](Interface.lean) |
| Assembly: the base flow plus the sum of the layers is the solution, with its datum, forces, blowup and uniqueness | [`xClassBlowupStatement_of_steps`](Assembly.lean) |

The design step shows that every datum has an admissible design. The skeleton step is an induction over the stages, through growth, the blending of the two controls, steering and the kick, and each phase is controlled by a bootstrap for the stage equations; `Skeleton.closed` assembles the statement `Statement` from its parts through `Statement.proof`. The cascade step builds each layer level by level with a two-scale expansion and proves that it is exact on the core and has the right regularity, parity, support and forces; `Cascade.closed` assembles the three parts of the cascade lemma through `CascadeLemmaClosed.proof`. The interface step needs $N_1$ to be large.

[`StaircaseBlowupStatement.proof`](Outline.lean) is the theorem in its internal form, with the staircase, and [`External.ForcedBoussinesqBlowup.proof`](Proofs/External/Blowup.lean) derives the statement of the statement file from it. Each part of the argument is a proposition with a theorem named `.proof`, so the statement files of a step can be read without its proofs.

## Certified computation

Since the proof is analytic, it has no data tables and no certificate files. Some elementary inequalities, such as $e\leq3$ or $2<e$, are proved with the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean), most of them in [`Skeleton/`](Skeleton). SymLean evaluates elementary functions with interval kernels from [FloatLib](https://github.com/lean-dojo/FloatLib).

Besides Mathlib, the analysis underneath comes from two places. [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) supplies partial derivatives, the regularity of the Laplacian, integration by parts for compactly supported functions and the smoothness of integrals in a parameter. The `BoussinesqBlowup` library of level 5 supplies the planar definitions, curl inversion, potential theory and the uniqueness argument.

## Understanding the constants

Which values does Lean fix in this proof, and how much does a layer grow in one stage? [`Constants.lean`](Constants.lean) puts the numbers of the proof into our [web of constants](../Constants/README.md).

The exponents of the schedule are definitions, so their values are theorems by definition. The direction of each says which way a different value would make the bound that it enters stronger: the gradient scale $N_m^\beta$ and the amplitude cap $N_m^{-7/8}$ are better with a larger exponent, the gauge $\Pi_m$ and the level gain $\Pi_m^5N_m^{-7/8}$ with a smaller one.

| Quantity | Value in Lean |
|---|---|
| Exponent $\beta$ of the gradient scale $N_m^\beta$ | $1/8$ |
| Exponent of the amplitude cap $\lvert\Theta_m\rvert\leq C_\Theta N_m^{-7/8}$ | $7/8$ |
| Powers of $N_{m-1}$ and of $\log N_m$ in the gauge $\Pi_m$ | $4$ and $10$ |
| Power of the gauge in the level gain $\Pi_m^5N_m^{-7/8}$ | $5$ |
| The integral $I_0$ of Lemma S | $1/2\leq I_0\leq\log2$ |
| Growth of a stage from the second on | at least $3/2-\varepsilon$ |
| Growth of the first stage | at least $1+\log2$ |

Lemma S bounds the growth of the new layer of a stage $m\geq2$, in logarithm between its target time $t_a$ and its landing $t_b$, through an integral:

$$
\log\frac{\lvert\Theta_m(t_b)\rvert}{\lvert\Theta_m(t_a)\rvert}\geq1+I_0-\varepsilon,\qquad I_0=\int_0^1\frac{d\tau}{(1+\tau^2/2)^2(1+\tau)}.
$$

The library itself proves $I_0\geq0$, which is all that its choice of windows needs, and the upper bounds $I_0\leq1$ and $I_0\leq\log2$. The integrand is decreasing, so $I_0$ is at least a lower Riemann sum, and eight steps give $I_0\geq1/2$ (the sum is about $0.5086$). The `propagate_constants` command derives from it the growth $3/2-\varepsilon$ of the later stages, together with its Lean proof. The first layer grows by at least $1+\log2$.

The letters of the design and of the windows are chosen in the proof, so they are not constants of the web.

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Outline.lean`](Outline.lean), [`Solution.lean`](Solution.lean) | The six steps in order; the theorem under its public name |
| [`Design.lean`](Design.lean), [`Design/`](Design) | Definitions of the construction and the choice of the parameters |
| [`Skeleton.lean`](Skeleton.lean), [`Skeleton/`](Skeleton) | The stage equations and the induction over the stages |
| [`Gauge.lean`](Gauge.lean), [`Gauge/`](Gauge) | Bounds for the time derivatives of the stage states |
| [`Cascade.lean`](Cascade.lean), [`Cascade/`](Cascade) | The layers, the two-scale expansion and the cascade lemma |
| [`Interface.lean`](Interface.lean), [`Interface/`](Interface) | From the gauge bounds to the hypotheses of the cascade |
| [`Assembly.lean`](Assembly.lean), [`Assembly/`](Assembly) | The solution, its forces, the blowup and the uniqueness |
| [`Framework/`](Framework) | Tools: ordinary differential equations (comparison, bootstrap, propagators), inequalities between powers, planar calculus |
| [`Statement/`](Statement), [`Proofs/`](Proofs) | The definitions of the statement file, repeated in the library, the bridge to them, and one module of definitions for the tools on ordinary differential equations |
| [`Constants.lean`](Constants.lean) | The numbers of the proof in the web of constants |

Start with `Outline.lean`, then read the module text at the head of each step file. Inside a step, `Statement/` holds the propositions, `Proofs/` their proofs, and `Construction/` and `Framework/` the objects and lemmas they use. The planar objects that this proof shares with the other proofs of levels 5 and 6 (the Boussinesq system, the Biot–Savart law, the uniqueness class) are in [`BoussinesqBlowup/`](../BoussinesqBlowup/README.md).

To build this part of the library:

`lake build AffineCore`

## Further reading

- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-5.pdf)
- [Level 5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-5.html)
- [Previous level: the Hou–Luo model](../HouLuo/README.md)
- [The other theorem of level 5: forced Boussinesq for every buoyancy constant](../BoussinesqBlowup/README.md)
- [Next level: forced Euler](../EulerBlowup/README.md)
