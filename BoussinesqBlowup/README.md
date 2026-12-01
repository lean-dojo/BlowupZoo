# Level 5: Forced Boussinesq for every buoyancy constant

[`Boundary/`](Boundary/README.md) has the blowup at the boundary after Chen and Hou, for the 2D Boussinesq equations in the half-plane, conditional on stated numerical bounds. The rest of this folder is the forced blowup of Alpöge and Buckmaster, and this page is about it.

The temperature of the Boussinesq system appeared at level 4.5 only through a one-dimensional model at the wall. Here we have the planar system itself, with a buoyancy constant $\kappa$ in front of the temperature. Does the blowup depend on how strong the buoyancy is? The planar Boussinesq system with buoyancy constant $\kappa$ couples a temperature $\theta$, a velocity $u$ and a pressure $p$,

$$
\partial_t\theta+(u\cdot\nabla)\theta=f_\theta,\qquad\partial_tu+(u\cdot\nabla)u+\nabla p=\kappa\theta e_2+f_u,\qquad\mathrm{div}\thinspace u=0,
$$

where $e_2$ is the vertical unit vector, the direction in which the buoyancy acts, and $(f_\theta,f_u)$ are forces.

The theorem says that for every $\kappa>0$ there are smooth compactly supported forces and a smooth solution whose temperature stays bounded while its gradient and its vorticity become unbounded at a finite time. It follows from the theorem of [`AffineCore/`](../AffineCore/README.md), which is the case $\kappa=1$ from an explicit datum, by rescaling the temperature. So for a theorem that does not fix the datum, the strength of the buoyancy does not matter. The forces are part of the construction: the theorem gives some smooth forces, it does not take a given force.

This folder also holds the planar objects and estimates that the affine-core proof and the forced Euler proof of level 6 use, and most of its modules are there for those two proofs. It keeps the original proof of this level, a tower of layers in the plane with interval certificates, in [`Original/`](Original/README.md).

## What we prove

The comparator statement, [`boussinesq_smooth_force_blowup`](../ComparatorChallenges/BoussinesqBlowup.lean), takes a real number $\kappa>0$ and establishes a time $T>0$, fields $\theta$, $u$, $p$ and forces $f_\theta$, $f_u$ on $[0,T)\times\mathbb{R}^2$ with the following properties, where every time $t$ is in $[0,T)$ and $\omega=\mathrm{curl}\thinspace u$ is the vorticity:

- **Classical solution.** $\theta$, $u$ and $p$ are $C^\infty$ on $[0,T)\times\mathbb{R}^2$. The velocity is divergence-free at every point, $u(t)$ and $\theta(t)$ are square-integrable, and the two equations above hold at every point, with the time derivative from the right at $t=0$.
- **Symmetry and support.** $\theta(t)$, $u(t)$, $f_\theta(t)$ and $f_u(t)$ are odd under $x\mapsto-x$. The initial values $\theta(0)$ and $u(0)$ have compact support.
- **Smooth forces.** $f_\theta$ and the two components of $f_u$ are $C^\infty$ on $[0,T)\times\mathbb{R}^2$, vanish outside a fixed ball, and have every derivative of every order bounded there.
- **Blowup.** The temperature is bounded on $[0,T)\times\mathbb{R}^2$. There is a function $g$ with $g(t)\to\infty$ as $t\uparrow T$ such that at every time $t$ the gradient $\lvert\nabla\theta(t,x)\rvert$ is at least $g(t)$ at some point $x$, and the supremum of the vorticity has limit superior infinity:

  $$
  \sup_{[0,T)\times\mathbb{R}^2}\lvert\theta\rvert<\infty,\qquad\sup_x\lvert\nabla\theta(t,x)\rvert\geq g(t)\longrightarrow\infty,\qquad\limsup_{t\uparrow T}\thinspace\sup_x\lvert\omega(t,x)\rvert=\infty.
  $$

- **Uniqueness.** On every $[0,T']$ with $0<T'<T$ the pair $(\theta,u)$ lies in a class of locally Lipschitz pairs with energy and gradients bounded on $[0,T']$ and $u$ divergence-free almost everywhere, which solve the temperature equation almost everywhere and the momentum equation weakly against divergence-free test fields. Every member of that class with the same forces and the same values at $t=0$ equals $(\theta,u)$ on $[0,T']$.

The theorem covers every $\kappa>0$. Unlike the affine-core theorem, it does not name the datum. The statement file imports only Mathlib, and [`Solution.lean`](Solution.lean) proves the theorem under the same name.

The library states the theorem as `GradientBlowup`, in [`Main.lean`](Main.lean), with a staircase in place of $g$: step times $t_n$ that increase from $t_0=0$ to $T$, and positive heights $h_n$ that grow faster than any geometric sequence and tend to infinity along the stages, with

$$
\lvert\nabla\theta(t,x)\rvert\geq\frac{h_n}{2}\quad\text{at some point }x,\qquad t_n\leq t<t_{n+1}.
$$

It is proved as [`gradientBlowup_of_affineCore`](Outline.lean), and the solution module takes $g(t)=h_n/2$ for $t_n\leq t<t_{n+1}$.

## Comparison with the original result

Our starting point is Theorem 1.1, stated at $\kappa=1$, of:

L. Alpöge and T. Buckmaster, *Blowup for the Boussinesq equations with smooth forcing*, manuscript, posted September 2026. [PDF](https://cims.nyu.edu/~tristanb/boussinesq.pdf).

This theorem is theirs, and so is the Lean code in [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean), which we moved onto [SymLean](https://github.com/lean-dojo/SymLean) and [PDEAtlas](https://github.com/lean-dojo/PDEAtlas).

We've read Theorem 1.1 next to the Lean statement. Lean keeps the blowup, smooth odd forces, and uniqueness in a larger class than the theorem prints (their Proposition 10.2). What it doesn't keep is the datum. The paper starts from an explicit temperature with the fluid at rest, and Lean only says the data have compact support. The one ball that holds $\theta$, $u$ and $\omega$ up to the blowup time is gone too, and the [statement sheet](https://lean-dojo.github.io/BlowupZoo/sheets/level-5.pdf) has the rest, clause by clause. The affine-core theorem keeps the datum and the ball for $\theta$ and $\omega$.

At $\kappa=1$ the momentum equation is the paper's. The other buoyancy constants come from the rescaling below, which works because the theorem does not fix the data. The function $g$ of the blowup clause is another form of the paper's limit: a function that tends to infinity and that some point reaches at every time is the same as $\sup_x\lvert\nabla\theta(t,x)\rvert\to\infty$.

The statement shares its conventions with the affine-core theorem. The time derivative is taken within $[0,\infty)$, from the right at $t=0$, and the uniqueness class asks for the momentum equation only weakly, against divergence-free test fields, so the pressure does not appear in it.

The outline module cites the same three public papers as the [affine-core outline](../AffineCore/README.md). It cites the third, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1), for its Section 1.1, where Alpöge and Buckmaster announce the forced Boussinesq blowup and its Lean proof. The announcement has the forces $C^\infty$ up to and including the singular time. Lean states their bounds on $[0,T)$, and these bounds extend the forces and all their derivatives continuously to $[0,T]$.

## From one buoyancy constant to all

The work is in the affine-core theorem. This folder adds two short steps, both in [`Outline.lean`](Outline.lean).

The first step is the buoyancy constant $1$. The affine-core theorem is proved in an internal form with a staircase, [`StaircaseBlowupStatement`](../AffineCore/Assembly/Statement/Blowup.lean): amplitudes that tend to infinity along the stages, with $\lvert\nabla\theta(t,x)\rvert$ at least half the amplitude of the current stage at some point $x$, at every time $t$. This gives the function $g$ of the blowup clause. The internal form holds for every amplitude $A_0\geq1$ and every admissible cutoff. Take $A_0=1$ and one cutoff. The form then has every clause needed for $\kappa=1$, and six more, which are dropped: the two on the datum, the common support ball, the Biot–Savart law, the pressure at the origin, and the clause that the supremum of $\lvert\nabla\theta\rvert$ tends to infinity, which the staircase implies ([`gradientBlowupAt_one_of_affineCore`](Outline.lean)). The affine-core theorem is stated with the definitions of `Main.lean` and with the same record `Staircase`, so this step only selects clauses.

The second step is every buoyancy constant. Let $(\theta,u,p,f_\theta,f_u)$ be a solution for $\kappa=1$, and let $\kappa>0$. Then

$$
\left(\frac{\theta}{\kappa},\ u,\ p,\ \frac{f_\theta}{\kappa},\ f_u\right)
$$

is a solution for $\kappa$: the buoyancy term $\kappa(\theta/\kappa)$ is the old one, so the momentum equation does not change, and the temperature equation is linear in the pair $(\theta,f_\theta)$ for a fixed velocity. Smoothness, oddness, supports, the bounds on the forces and the blowup survive a constant factor, and the staircase keeps its times while its heights are multiplied by the same factor as the temperature gradient. Uniqueness transfers too, because a competitor for $\kappa$ with its temperature multiplied by $\kappa$ is a competitor for $\kappa=1$ ([`boussinesq_rescale`](Rescaling.lean), [`gradientBlowup_of_affineCore`](Outline.lean)).

The rescaling step holds for every time, solution and forces with the properties of the statement at one constant, not only for the constructed ones.

The original proof of this level builds the solution in the plane directly: a tower of layers, each a stage of a reduced system of ordinary differential equations, with interval certificates on eight cells of the box of stage parameters. It is kept in [`Original/`](Original/README.md) as the library `BoussinesqBlowupOriginal`, and it proves the same proposition under the name `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup`.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean), where the theorem is proved from the affine-core theorem in two steps.

| Step | Main result |
|---|---|
| The buoyancy constant $1$, from the affine-core theorem at $A_0=1$ | [`gradientBlowupAt_one_of_affineCore`](Outline.lean) |
| Every buoyancy constant, by rescaling the temperature and its force | [`boussinesq_rescale`](Rescaling.lean), [`gradientBlowup_of_affineCore`](Outline.lean) |

For the theorem of this level, read [`Main.lean`](Main.lean) (the statement and its objects), [`Rescaling.lean`](Rescaling.lean), [`Outline.lean`](Outline.lean) and [`Solution.lean`](Solution.lean). The solution module imports no generated certificate module, directly or through other modules. It reads the theorem through [`Num/Cert/Final01.lean`](Num/Cert/Final01.lean), which only gives the result of `Outline.lean` the name `BoussinesqBlowup.Num.Cert.gradientBlowup` that the solution module uses.

## Certified computation

The theorem of this level uses no interval certificate, since the affine-core proof uses none. The certificates of this folder serve the forced Euler proof of level 6, which reads them in `EulerBlowup.Num.Cert.FinalPrime`. They prove the landing windows `LandingWindowsW`: numbers that bound every solution of the stage equation from the box of stage parameters, for every dressing in a box of perturbations. [`landingWindowsW_of_dcerts`](Num/Final.lean) takes a sound table of the smooth step and checked dressed cells, and returns the windows as a statement about real solutions of real differential equations that mentions no certificate.

The windows are proved by enclosing the solutions in tubes. A tube is a chain of pieces over intervals of slow time; on each piece every unknown lies between a lower and an upper wall, a polynomial with integer coefficients on the scale $2^{-60}$. A solution that starts inside cannot leave if the field points strictly inward wherever it touches a wall (`tube_invariant_piece`), so only this inflow condition has to be checked, leaf by leaf, with the interval evaluators `evalI` and `evalD`. The smooth step, which on $[0,1]$ is

$$
\eta(y)=\frac{1}{Z}\int_0^y\exp\left(-\frac{1}{s(1-s)}\right)ds,\qquad Z=\int_0^1\exp\left(-\frac{1}{s(1-s)}\right)ds,
$$

has no closed form, so the checker reads it from a certified table of $128$ cells of width $1/128$ (`TableSound`). The checks are decidable statements about integers and rationals, and the generated modules under [`Num/Cert/`](Num/Cert) prove them with `decide +kernel`, so the kernel itself runs every computation. Outside `Original/` the folder evaluates a checker on stored data in Lean's kernel, mostly in the generated modules, and calls the `cega` tactic of SymLean, each call for one bound or a few.

Here the box of stage parameters is restricted to the first cell of the $\psi_0c_0$ axis, $\psi_0c_0\leq1/800$, the only one that the stages visit: a base stage has $c_0=0$, and every later stage has $\psi_0\leq1/800$. The original proof certifies all eight cells.

## Understanding the constants

Which number does each certificate prove, which later bounds follow from it, and how much room is left where the perturbed stages are folded into the boxes of the certificates? [`Num/Constants.lean`](Num/Constants.lean) puts the numbers that the certificates prove into our [web of constants](../Constants/README.md).

Each window is one inequality, at every run of the stage equation from the box or at the end of every hump after it, and each side of it is a constant. The certificate proves most windows twice, a wide window and its narrow hull, and both are values of the same constant. Three families are certified: the landing windows of the big and of the small additive box, and the crossing windows of the realized big box.

| Quantity | Certified bound |
|---|---|
| Normalizing constant $Z$ of the smooth step, carried by the windows | $0.0070298584058\leq Z\leq0.0070298584238$ |
| $Z$, from the certificate of the smooth-step table | $0.00702985840660\leq Z\leq0.00702985840682$ |
| Slope of the smooth step | at most $e^{-4}/Z$, about $2.6054$ |
| End of every stage of the big additive box, in slow time | $3.5$ (hull), $3.8$ (wide window) |
| Crossing time of every run of the small additive box | between $1.8994$ and $1.9084$ |
| Bound of the curve that follows $C$ | $6$ |

The normalizing constant has three enclosures: the crude one $0.00702\leq Z\leq0.00704$, the certified one that the windows carry, and a sharper one that the certificate of the table proves on the way without keeping it. The web compares values to one part in $10^7$, so it does not tell the sharpest enclosure from the next one, and the slope bound, about $2.6054$, follows from the lower bound that the windows carry.

The tower delivers dressings in realized boxes, where part of the error of $C'$, the term $\Lambda C$, is not additive. Folding along a $C^1$ curve that follows $C$ moves it into the additive part, and the folded dressing lies in the additive box when the bound $c$ of the curve satisfies a linear condition. For the big box this condition is

$$
0.00032\thinspace c+10^{-10}\leq0.002,
$$

and with $c=6$ it closes with a margin of about $8\cdot10^{-5}$ in the additive error. Lean derives the windows of the realized boxes from those of the additive boxes through the fold. The windows are certified on the first cell $\psi_0c_0\in[0,1/800]$, so a constant here is a bound over that cell only.

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Main.lean`](Main.lean), [`Rescaling.lean`](Rescaling.lean), [`Outline.lean`](Outline.lean), [`Solution.lean`](Solution.lean) | The statement, the rescaling in $\kappa$, the two steps, the theorem under its public name |
| [`Basic.lean`](Basic.lean), [`Elementary.lean`](Elementary.lean), [`Reduced.lean`](Reduced.lean), [`OverTiltProfile.lean`](OverTiltProfile.lean) | Elementary facts about the objects of the statement, real bounds, the reduced stage equation, the hump profile |
| [`Analysis/`](Analysis), [`Kit/`](Kit) | $C^k$ norms, Taylor expansions, families of fields along a path; ordinary differential and Volterra equations, continuity arguments, propagators |
| [`Hypotheses.lean`](Hypotheses.lean), [`Hypotheses/`](Hypotheses), [`Lit/`](Lit) | Two results from the literature, potential theory in the plane and a Bogovskii operator on an annulus, stated and then proved, with the Calderón–Zygmund and Schauder theory they use |
| [`CurlInversion/`](CurlInversion), [`Uniqueness/`](Uniqueness) | Inverting the curl with compact support; uniqueness in the Lipschitz class |
| [`ReducedSystem/`](ReducedSystem) | The stage equation, its runs, comparison bounds and landing windows |
| [`Num/`](Num) | Interval certificates for the landing windows: formats, checkers with soundness proofs, generated data in `Num/Cert/`, and the certified numbers in the web of constants |
| [`Layer/`](Layer), [`TowerData/`](TowerData), [`TowerEstimates/`](TowerEstimates), [`Evolution/`](Evolution), [`StageStep/`](StageStep), [`Tower/`](Tower), [`SolutionConstruction/`](SolutionConstruction), [`Fan/`](Fan), [`Frame/`](Frame) | One layer and the tower of layers: the parts that the ring tower of the forced Euler proof shares with the plane |
| [`Original/`](Original/README.md) | The original proof of this level, a separate library |

The modules outside `Original/` and `Boundary/` form two libraries: `BoussinesqBlowup`, and `BoussinesqBlowupCertificates`, the generated certificate data under `Num/Cert/`.

To build this part of the library:

`lake build BoussinesqBlowup`

The original proof is the library `BoussinesqBlowupOriginal`, which is not part of plain `lake build`.

## Further reading

- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-5.pdf)
- [Level 5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-5.html)
- [The original proof of this level](Original/README.md)
- [Previous level: the Hou–Luo model](../HouLuo/README.md)
- [The other theorem of level 5: forced Boussinesq from an explicit datum](../AffineCore/README.md)
- [Next level: forced Euler](../EulerBlowup/README.md)
