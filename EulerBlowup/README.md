# Level 6: The forced Euler equations

Apart from [`Boundary/`](Boundary/README.md), which has the blowup at the boundary after Chen and Hou for the 3D axisymmetric Euler equations in a cylinder, conditional on stated numerical bounds, this folder and this README are about the forced blowup of Alpöge and Buckmaster.

Level 5 built smooth forced blowups for the Boussinesq system in the plane, from towers of layers of growing frequency. Can such a tower be carried into three dimensions? With a force $f$, the incompressible Euler equations on $\mathbb R^3$ are

$$
\partial_t u+(u\cdot\nabla)u+\nabla p=f,\qquad \mathrm{div}\thinspace u=0.
$$

Alpöge and Buckmaster's theorem gives a smooth force that vanishes outside a ball, with all its derivatives bounded up to a finite time $T$. It also gives a smooth solution from compactly supported data whose vorticity becomes unbounded at $T$. It is an existence statement: some smooth force and some smooth datum lead to blowup. The force is part of the construction, and the theorem does not take a given force.

The flow is an axisymmetric ring with swirl, and the swirl plays the part of the temperature. This lets the proof carry the tower of layers of the original planar proof of level 5, kept in [`BoussinesqBlowup/`](../BoussinesqBlowup/README.md), over to the meridional half-plane of the ring. It does not use the affine-core proof. It rests on interval certificates that Lean's kernel, the small program that checks every proof, evaluates.

This is the level where the ladder reaches the three-dimensional Euler equations themselves. It has two more Lean proofs of blowup, both without a force, each a different theorem with a different proof: on $\mathbb R^3$ in [`Euler/`](../Euler/README.md), and on the torus in [`Euler/Torus/`](../Euler/Torus/README.md). The [page of level 6](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html#comparison) sets the three side by side.

## What we prove

The comparator statement [`euler_smooth_force_blowup`](../ComparatorChallenges/EulerBlowup.lean#L64) has no hypotheses. It gives a time $T>0$, a velocity $u$, a force $f$ and a pressure $p$ on $[0,T)\times\mathbb R^3$ with the following properties, where every time $t$ is in $[0,T)$:

- **Classical solution.** $u$ and $p$ are $C^\infty$ on $[0,T)\times\mathbb R^3$. The velocity is divergence-free at every point and square-integrable at every time, and the momentum equation holds at every point, with the time derivative from the right at $t=0$.
- **The datum.** $u(0)$ has compact support.
- **The force.** Each component of $f$ is $C^\infty$ on $[0,T)\times\mathbb R^3$, vanishes outside a fixed ball, and has every derivative of every order bounded there.
- **Blowup of the vorticity.** There is a function $g$ with $g(t)\to\infty$ as $t$ increases to $T$ such that at every time $t$ the vorticity $\omega=\mathrm{curl}\thinspace u$ has $\lvert\omega(t,x)\rvert\ge g(t)$ at some point $x$.
- **The time integral diverges.** For every $M$ there are a time $T'<T$ and an integrable function $h\ge0$ on $[0,T']$ with $\int_0^{T'}h\ge M$, such that at every time $s$ in $[0,T']$ we have $\lvert\omega(s,x)\rvert\ge h(s)$ at some point $x$. So

  $$
  \int_0^T\lVert\omega(t)\rVert_{L^\infty}\thinspace dt=\infty.
  $$

- **Uniqueness.** On every $[0,T']$ with $0<T'<T$ the velocity lies in a class of weak solutions. Its members are locally Lipschitz in time and space jointly, with bounded energy and bounded gradient, are divergence-free almost everywhere, and solve the momentum equation with the force $f$ weakly against divergence-free test fields. Every member of that class with the same initial velocity equals $u$ on $[0,T']$.

The statement file imports only Mathlib. Neither sup norm of the vorticity appears in it literally: both clauses are stated through lower bounds for $\lvert\omega(t,x)\rvert$ at some point $x$, which may change with $t$. The library proves it as [`euler_smooth_force_blowup`](Solution.lean#L27).

Inside the library the theorem is stated for a ring of every radius $r_0>0$, with more clauses, as [`LocalizedRingBlowup`](Geometry/Statement.lean#L132):

- **Axisymmetry.** The flow and the force are axisymmetric.
- **Supports.** The datum vanishes closer than $r_0/2$ to the axis. The datum, and at every time the angular momentum and the vorticity, vanish outside the torus of tube radius $r_0/4+r_0/10^7$ around the circle of radius $r_0$. The force vanishes closer than some $\delta>0$ to the axis and outside the larger torus of tube radius $3r_0/4+r_0/10^7$.
- **Swirl.** The initial angular momentum $\Gamma=ru_\varphi$ is not zero.
- **Where it blows up.** Let $A$ be the height of a staircase that tends to infinity as $t$ increases to $T$. At every time some point of the smaller torus has $\lvert\nabla\Gamma\rvert\ge A/2$, and some point of it has $\lvert\omega\rvert\ge A/(2r_0)$. So the point $x$ of the vorticity clause can be taken in the smaller torus.
- **Bounds.** The change of the angular momentum, the axial velocity and the radial velocity stay bounded.

The public statement is this theorem at $r_0=1$.

## Comparison with the original result

Our starting point is Theorem 1.1 of:

L. Alpöge and T. Buckmaster, *Blowup for the Euler equations with smooth forcing*, manuscript, posted in September 2026. [PDF](https://cims.nyu.edu/~tristanb/euler.pdf).

The PDF has no author line, but it calls the Boussinesq manuscript of level 5 the companion construction of Alpöge and Buckmaster, and the Lean code that our proof comes from is theirs:

L. Alpöge and T. Buckmaster, [*fluid_lean*](https://github.com/tristanbuckmaster/fluid_lean), Lean code, 2026.

We've read the two side by side, and Lean keeps the core: the blowup of $\lVert\omega(t)\rVert_{L^\infty}$ and of its time integral, a force that stays smooth up to $T$, and uniqueness in the paper's own class. The comparator statement drops the ring, though: the torus, the axisymmetry, the swirl and zero meridional velocity of $u_0$, the bounds (1.2) on $\Gamma$ and on the meridional velocity, and the blowup of $\nabla\Gamma$. Most of that is back in the library statement above. Not quite all, since it has no zero meridional velocity, no general height and no single torus for the datum and the force.

The modules cite these public papers, the first three for the method of layers at different scales:

- D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform* $C^{1,1/2-\epsilon}\cap L^2$ *force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1). Forced Euler blowup with a force of limited regularity.
- D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D incompressible porous media (IPM) equation with a smooth source*, [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3).
- D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, *Finite-time singularity via multi-layer degenerate pendula for the 2D Boussinesq equation with uniform* $C^{1,\sqrt{4/3}-1-\epsilon}\cap L^2$ *force*, [Adv. Math. 480 (2025), article 110480](https://doi.org/10.1016/j.aim.2025.110480).
- L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Extending the Córdoba–Martínez-Zoroa IPM blow-up to uniformly space-time smooth forcing*, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1), cited for its Section 1.1, where Alpöge and Buckmaster announce the forced Euler blowup for axisymmetric flows with swirl and its Lean proof.
- J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, [Comm. Math. Phys. 94 (1984), 61–66](https://doi.org/10.1007/BF01212349), cited for the role of the integral of the vorticity.

Two choices are worth keeping in mind. The announcement has the force $C^\infty$ up to and including the singular time. Lean states the bounds of the force on $[0,T)$, and they extend the force and all its derivatives continuously to $[0,T]$. The divergent integral is the quantity of the criterion of Beale, Kato and Majda. The proof does not use their criterion, though: it proves the divergence of the integral directly, from the bounds of the stages.

## From a planar tower to a ring

Take a flow that is symmetric under rotations about the vertical axis, with swirl. In the meridional half-plane of the coordinates $(z,r)$ we write $v$ for the meridional velocity, $\omega$ for its vorticity and $\Gamma=ru_\varphi$ for the angular momentum. Without a force,

$$
\partial_t\Gamma+v\cdot\nabla\Gamma=0,\qquad \partial_t\omega+v\cdot\nabla\omega=\frac{v_r}{r}\thinspace\omega+\frac{\partial_z(\Gamma^2)}{r^3}.
$$

So $\Gamma$ is transported by the flow, and it drives the vorticity through the torque $\partial_z(\Gamma^2)/r^3$. Over a strong background swirl $\bar\Gamma$ it plays the part that the temperature plays in the planar Boussinesq system, with the effective buoyancy coefficient

$$
\kappa_{\mathrm{eff}}=\frac{2\bar\Gamma}{r^3}
$$

of [`kappaEff`](Geometry/Objects.lean#L275). The design takes the background swirl $10^5r_0^3/2$, so the effective buoyancy of the base is $10^5$ at every radius.

So we can build the tower of layers of the planar proof in the half-plane, around a moving centre near the ring of radius $r_0$, turned by a steering flow. Every effect of the ring, from the stretching term $(v_r/r)\thinspace\omega$ to the drift of the centres of the layers, is absorbed as a perturbation of the one planar system of ordinary differential equations that governs a stage. What the tower delivers on the half-plane is a ring design: the swirl and the vorticity, with their residuals in the two equations above.

The only numerical input is a set of bounds for that planar system, the landing windows `LandingWindowsW`. They hold for every run of the perturbed stage system that starts in a given box of parameters. They give intervals for the crossing time and for the state at the end of the stage, a bound for its duration, and signs of the landing value that bracket its zero.

Then we need a flow in space. Its velocity is the Biot–Savart velocity of the lifted vorticity plus the swirl, and read back in the half-plane it is the velocity law that the design uses. The force exists because the vorticity residual has zero moment, and the pressure comes from a Poincaré lemma. Lower bounds for the vorticity along the stages give the blowup and the divergent integral. Uniqueness is an energy estimate in which the pressure drops out.

It remains to handle the radius. The tower needs a core of radius at least 1, the scale of the planar construction, and at most a quarter of the ring radius, so the flow is built for $r_0\ge4$. The scaling of the Euler equations gives every smaller radius.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean), which tells the proof in thirteen steps: a ring design on the half-plane at every radius $r_0\ge4$, then its lift to space.

| Step | Main result |
|---|---|
| The first stage, from the landing windows | [`base_exists_ring`](Tower/BaseRun/Existence.lean#L44) |
| The candidate stages over the values of a control, extended in time | [`local_step`](Evolution/LocalStep.lean#L414) |
| The value of the control whose run ends in the state that the next stage needs | [`theoremH_ring`](StageStep/NextStage/Statement/SelectedMember.lean#L872) |
| Bounds for the older layers during a stage | [`theoremR_ring`](TowerEstimates/Conclusion.lean#L319) |
| The whole tower, by induction | [`towerExists_ring`](Tower/Gluing.lean#L1365) |
| A ring design at every radius $r_0\ge4$ | [`ringDesignExists`](SolutionConstruction/TimeRegularity/Design.lean#L1159) |
| The Biot–Savart velocity, read back in the half-plane, is the velocity law of the design | [`kaxiFacts`](Ring3D/Potential.lean#L1044) |
| The force, from the residuals of the design | [`polPair_exists`](Ring3D/Assembly.lean#L142) |
| The pressure, for which the equations hold | [`designed_classical3`](Ring3D/Assembly.lean#L767) |
| The divergent time integral of the vorticity | [`readout_bkm3`](Ring3D/Readout.lean#L316) |
| Uniqueness in the Lipschitz class | [`uniqueness_lipschitz3`](Ring3D/Uniqueness.lean#L809) |
| Every smaller radius, by scaling | [`statementAt_rescale`](Ring3D/Rescale.lean#L583) |
| The lift to space of a ring design | [`theorem01prime_of_design'`](Outline.lean#L305) |
| The ring theorem, with the landing windows as its hypothesis | [`theorem01prime`](Outline.lean#L399) |

[`Num/Cert/FinalPrime.lean`](Num/Cert/FinalPrime.lean#L111) supplies the windows from the certificates of [`BoussinesqBlowup/Num/`](../BoussinesqBlowup/Num), and [`Solution.lean`](Solution.lean#L27) reads the public statement off at $r_0=1$.

The facts from the literature that the lift uses are proved in the library: potential theory in $\mathbb R^3$ ([`potential_theory_R3`](Ring3D/Lit3/PotentialTheory3.lean#L1486)), and in the plane potential theory and a Bogovskii operator on an annulus, in [`BoussinesqBlowup/Lit/`](../BoussinesqBlowup/Lit). So the lift to space has the ring design as its only hypothesis.

## Certified computation

The landing windows and the constants they use are proved by evaluations in Lean's kernel of a checker on stored data, in `BoussinesqBlowup/Num/` and `BoussinesqBlowup/Lit/`, most of them in generated certificate modules. In this folder [`landingWindowsW_cert`](Num/Cert/FinalPrime.lean#L106) assembles the windows from the dressed cell certificate. The ring needs only the dressed certificates, since its base stage runs in an additive dressing box instead of the exact reduced equation.

This folder itself calls the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean), most often in `StageStep/`. Most calls prove one inequality between explicit constants, such as $e^3\le20.1$ or $0.99995\le\cos0.01$. The others prove a two-sided bound for such a constant, or bound an expression in one or more variables from bounds on those variables. The modules of `BoussinesqBlowup/` call `cega` too, and SymLean's `cas` tactic closes many routine goals.

The partial derivatives and their calculus, the integration by parts against test functions behind `potential_theory_R3`, and the pressure lemma of the lift come from [PDEAtlas](https://github.com/lean-dojo/PDEAtlas).

## Understanding the constants

How much room does the ring leave? The theorem states round numbers: the datum stays $r_0/2$ away from the axis, the flow stays inside a torus of tube radius $r_0/4+r_0/10^7$, and the term $r_0/10^7$ of that radius is the budget for the travel of the centre of the layers.

In [`Constants.lean`](Constants.lean) we register these numbers in our [web of constants](../Constants/README.md). They are the tube radii of the tori outside which the flow and the force vanish, the distances to the axis below which the datum and the force vanish, and the radius 4 from which the ring design is built. Two more follow the centre: a floor for the logarithm of the frequencies that pass the explicit ring thresholds, and the travel itself. A point closer than $(1-\rho)r_0$ to the axis is farther than $\rho r_0$ from the circle of radius $r_0$, so each torus also keeps the fields off the axis. The `propagate_constants` command at the end of the module derives these values together with their Lean proofs:

| Quantity | In the theorem | Proved by propagation |
|---|---|---|
| Distance to the axis below which the datum vanishes | $r_0/2$ | $(3/4-10^{-7})\thinspace r_0$ |
| Distance to the axis below which the force vanishes | some $\delta>0$ | $(1/4-10^{-7})\thinspace r_0$ |
| Travel of the centre of the layers | budget $r_0/10^7$ | below $e^{-17617}\thinspace r_0$ |

The travel bound comes from the frequencies. Every frequency $N$ that passes the explicit ring thresholds has $\log N\ge80\thinspace(32\log80+80)\approx17618$, and the travel that it books is below $e^{-17617.9881}\thinspace r_0$. The budget is $10^{-7}\thinspace r_0\approx e^{-16.12}\thinspace r_0$.

The tube radius $r_0/4+r_0/10^7$ itself has no derivation: the budget $r_0/10^7$ is fixed in the design and in the statement, so the much smaller travel does not shrink it. The radius 4 comes from the core radius $1\le R_0\le r_0/4$, and the design fixes $R_0=1$.

## Navigating the formalization

Start with [`Outline.lean`](Outline.lean). The folders follow the steps of the construction in import order, and the module that closes a step describes the whole step in its module text.

| Folder or file | Contents |
|---|---|
| [`Outline.lean`](Outline.lean), [`Solution.lean`](Solution.lean), [`Ring.lean`](Ring.lean) | The steps and the ring theorem; the public statement; the definitions of the statement |
| [`Geometry/`](Geometry) | The ring, the meridional half-plane, the interface of the velocity law, the statement |
| [`Steering/`](Steering) | The steering flow on the ring |
| [`Layer/`](Layer) | One stage of the ring tower and the time rates of a layer |
| [`TowerData/`](TowerData) | The ring tower, its state, the step and its specification |
| [`TowerEstimates/`](TowerEstimates) | The older layers during a stage |
| [`Evolution/`](Evolution) | The local step in time and the analytic rows of the tower |
| [`StageStep/`](StageStep) | From one stage of the tower to the next |
| [`Tower/`](Tower) | The first stage and the whole tower |
| [`SolutionConstruction/`](SolutionConstruction) | The designed fields on the half-plane and the existence of a ring design |
| [`Ring3D/`](Ring3D) | The lift to space and the theorem at every radius |
| [`Num/`](Num) | The landing windows from the certificates |
| [`Constants.lean`](Constants.lean) | The numbers of the theorem in the web of constants |

The folders `Layer/`, `TowerData/`, `TowerEstimates/`, `Evolution/`, `StageStep/`, `Tower/` and `SolutionConstruction/` have the names of the planar steps in [`BoussinesqBlowup/`](../BoussinesqBlowup/README.md), which they follow and import. The solution module imports, directly or through other modules, most of `BoussinesqBlowup/` and nothing of `AffineCore/`.

To build this part of the library:

`lake build EulerBlowup`

## Further reading

- [The ladder notes of level 6, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-6/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.pdf)
- [Level 6 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html)
- [The entry of the zoo](https://lean-dojo.github.io/BlowupZoo/zoo/euler-forced.html)
- Previous level: the forced Boussinesq system, [for every buoyancy constant](../BoussinesqBlowup/README.md) and [from an explicit datum](../AffineCore/README.md)
- The other theorems of level 6: [unforced Euler in the whole space](../Euler/README.md) and [unforced Euler on the torus](../Euler/Torus/README.md)
- Next level: [the Boussinesq equations in the half-plane](../BoussinesqBlowup/Boundary/README.md) and [the axisymmetric Euler equations in a cylinder](Boundary/README.md)
