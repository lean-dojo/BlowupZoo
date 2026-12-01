# Level 6.5: The 2D Boussinesq equations in the half-plane

The blowups of level 6 take place in all of $\mathbb{R}^3$ or on the torus, where the fluid has no boundary. This folder puts a solid wall in its way. Chen and Hou proved that the 2D Boussinesq equations in the upper half-plane,

$$
\omega_t+u\cdot\nabla\omega=\theta_x,\qquad\theta_t+u\cdot\nabla\theta=0,
$$

with $u=(-\psi_y,\psi_x)$, $-\Delta\psi=\omega$ and $\psi=0$ on the boundary, blow up in finite time from smooth data of finite energy. Near the wall of a cylinder and at a small scale, the 3D axisymmetric Euler equations are a perturbation of this system, and the companion library [`EulerBlowup/Boundary`](../../EulerBlowup/Boundary/README.md) does the same for them.

The approach is the one we met at level 4 for the De Gregorio model: an approximate self-similar profile computed numerically, and stability around it in dynamically rescaled variables. The blowup is nearly self-similar and stable within its symmetry class. The proof of Chen and Hou has an analytic part, Part I, and a computer-assisted part, Part II with Appendix D of Part I, which checks finitely many families of inequalities for the computed profile and proves the velocity estimates with computed constants.

For the first time on the ladder, then, the theorems are conditional. We formalize the analytic part and take the computer-assisted part as hypotheses, so the theorems are implications, and BlowupZoo counts the result as **formalized conditionally on stated numerical bounds**, not as formalized. Lean checks every step from the hypotheses to the blowup, and the hypotheses are written out field by field, each with its equation in the papers.

## What we prove

There's no statement file for this level in [`ComparatorChallenges/`](../../ComparatorChallenges/README.md). Instead, [`Statement.lean`](Statement.lean) states the three theorems as propositions and proves nothing. To see what is claimed, read that module and the definitions it names in [`Interfaces/`](Interfaces). [`Outline.lean`](Outline.lean) proves them.

Each theorem holds for every profile $P$, all finite-rank data $D$ and all budgets $B$ (numbers and tables) that satisfy the four hypotheses listed below. The main one, [`Boussinesq.BoundaryBlowup.blowupFromBounds`](Outline.lean), is Part I, Theorem 1. It gives initial data $(\omega_0,\theta_0)$, a time $T\gt0$ and a classical solution on $[0,T)$ from these data with the following properties:

- **Smooth symmetric data.** $\omega_0$ and $\theta_0$ are smooth with compact support, $\omega_0$ is odd and $\theta_0$ is even in $x_1$, and $\theta_0=0$ on the axis $x_1=0$.
- **Finite energy.** At every time $t\lt T$ the velocity is in $L^2(\mathbb{R}^2_+)$, the vorticity is bounded, and both fields are smooth up to the boundary.
- **Finite-time blowup.** $\sup_{x\in\mathbb{R}^2_+}\lvert\omega(x,t)\rvert\to\infty$ as $t\to T^-$.

The other two theorems are about the dynamically rescaled equations of Part I, Section 2, with rescaled time $\tau$, and about the perturbation $W=(\omega-\bar\omega,\theta_x-\bar\theta_x,\theta_y-\bar\theta_y)$ of the profile $(\bar\omega,\bar\theta)$. The threshold of the energy is $E_\ast=5\cdot10^{-6}$.

- [`Boussinesq.BoundaryBlowup.stabilityFromBounds`](Outline.lean) is Part I, Theorem 3. Admissible data are $\omega_0\in C^{k,\alpha}$ and $\theta_0\in C^{k+1,\alpha}$ with $k\ge5$ and $0\lt\alpha\lt1$, with the symmetry and compact support. If the energy $E_{\mathrm{in}}$ of their difference from the profile is below $E_\ast$, the normalized rescaled equations have a global solution from these data that stays admissible, has the dilation rate $c_l(\tau)=\bar c_l$ of the profile, and stays near the profile for all $\tau\ge0$:

  $$
  \lVert\omega-\bar\omega\rVert_\infty,\quad\lVert\theta_x-\bar\theta_x\rVert_\infty,\quad\lVert\theta_y-\bar\theta_y\rVert_\infty\lt200E_\ast,\qquad\lvert u_x(\tau,0)-\bar u_x(0)\rvert,\quad\lvert c_\omega(\tau)-\bar c_\omega\rvert\lt100E_\ast.
  $$

- [`Boussinesq.BoundaryBlowup.finiteRankStabilityFromBounds`](Outline.lean) is Part I, Theorem 4. In addition the perturbation splits as $W=W_1+\hat W_2$ with the finite-rank data, and $E_4(W_1(\tau),W(\tau))\lt E_\ast$ for all $\tau\ge0$.

The four hypotheses are:

| Hypothesis | What it is |
| --- | --- |
| [`P.Spec`](Interfaces/ProfileSpec.lean) | Qualitative properties of the approximate profile $(\bar\omega,\bar\theta,\bar\psi,\bar\varphi^N,\bar\alpha_1)$: the symmetry, $C^{4,1}$ regularity up to the boundary, the Dirichlet problem for $\bar\psi$, the decay, and the vanishing of the Poisson error at the origin. |
| [`D.Spec P B`](Interfaces/Bundle.lean) | Qualitative properties of the velocity approximation and of the approximate space-time solutions of the modes. |
| [`VelocityEstimates P D B`](Interfaces/Bundle.lean) | Part II, Lemma 2.3 for the velocity approximation, with tables as constants, and the two bounds (5.60)-(5.61) and (5.102) of Part I that rest on it. Each is a bound for every vorticity of a class. |
| [`NumericalBounds P D B`](Interfaces/Bundle.lean) | The inequalities of Part I, Appendix D and of Part II. Every field is an inequality between numbers, or between tables at every point or pair of points; no field speaks of an arbitrary function. |

The budgets are parameters: a smaller stability rate or other tables give the same conclusion, as long as the inequalities hold. Every field has a docstring with its equation in the papers and the printed value where the papers print one. The page [What the boundary blowup assumes](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/boundary-blowup.html) lists all fields with this text.

Two theorems are about the hypotheses themselves. [`exists_scalarInequalities`](Interfaces/ScalarConsistency.lean) shows that the thirteen scalar inequalities of Part I, Appendix D.1 can hold together, for the rates that Part I prints. [`VelocityEstimates.of_velocity`](Stability/RemainderTables.lean) shows that the two bounds of Part I in `VelocityEstimates` follow from Part II, Lemma 2.3 when their tables are large enough.

Beyond these hypotheses, the headline theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only, and the library has no `sorry`.

## Comparison with the original result

The Lean proof follows the two papers of Chen and Hou, with Theorems 1, 3 and 4 of Part I as its starting point:

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data I: Analysis*, [arXiv:2210.07191v4](https://arxiv.org/abs/2210.07191v4).

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data II: Rigorous numerics*, [arXiv:2305.05660v3](https://arxiv.org/abs/2305.05660v3), with its supplementary material.

The equation numbers in the docstrings are those of these versions.

A few choices were needed to state the theorems in Lean. Theorems 3 and 4 are stated for compactly supported data: Theorem 4 as printed does not ask for compact support, but its proof uses it in Lemma 4.7 and for (4.47), and the blowup only needs such data. Theorem 3 measures the closeness of the data as Theorem 4 does, by $E_{\mathrm{in}}\lt E_\ast$. The condition $\partial_x\omega_0(0)\ne0$ of (4.47) is not a hypothesis: it follows from $E_{\mathrm{in}}\lt E_\ast$, since the decaying weight $\varphi_1$ of the energy forces $\lvert\omega_0-\bar\omega\rvert\le M\lvert x\rvert^2$ near the origin, so that $\partial_x\omega_0(0)=\bar\omega_x(0)\ne0$. The identity $\bar u_x(0)=c_\omega(\bar\omega)$ of (5.67) is a theorem for every profile with `P.Spec` (`FrozenProfile.Spec.strain_eq`). The two radii of the far-field treatment are parameters (`Budgets.boxEdge`, `Budgets.innerEdge`), and the analysis uses no property of them.

Other choices concern what the papers leave implicit or print only approximately. The Dirichlet problem alone does not determine a stream function, since $x_1x_2$ is harmonic and vanishes on the boundary, so `P.Spec` also asks the stream function $\bar\psi$ of the profile to be odd in $x_1$ and to grow more slowly than $\lvert x\rvert^2$. In the blowup theorem the finite energy of the solution also pins its velocity: two stream functions of the same vorticity differ by a harmonic function that vanishes on the boundary, and an $L^2$ gradient forces it to vanish. The weights, the couplings and the threshold are the decimals that Part I prints, as rational numbers. The footnote to (C.1a) says that the computations of the authors use double-precision values of these parameters, which can differ from the printed ones by the machine precision; every hypothesis of the library is stated with the printed decimals. One field of `NumericalBounds`, a point where the profile vorticity exceeds $200E_\ast$, is an inequality that the papers do not display. With the closeness to the profile, it makes the physical vorticity unbounded.

The local theory is a theorem here. Part I cites local well-posedness of the Boussinesq system (the footnote to (4.47), citing Chae, Kim and Nam) and uses it in the form of Lemma 4.7. In Lean it is `wellPosedness`, built on the half-plane theory of [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) (`PDE.Fluid.Boussinesq.HalfPlane`).

What the formalization does not capture:

- No profile is constructed, and no hypothesis is proved for one. Lean checks the implication, not the blowup itself.
- The proof of the velocity estimates, Part II, Section 4, with the sharp Hölder estimates of Part I, Section 3. The Lean proof uses these estimates only in the form of Part II, Lemma 2.3. PDEAtlas has Lemmas 3.1, 3.3, 3.4 and 3.5 of Part I as theorems (`PDE/Fluid/Incompressible/HalfPlane/SharpHolder/`), with their constants as integrals; this library does not use them.
- The numerical bounds. [`Interfaces/ScalarConsistency.lean`](Interfaces/ScalarConsistency.lean) proves only that the thirteen scalar inequalities can hold together, for the rates that Part I prints.
- Convergence. The theorems give closeness of the rescaled solution to the profile, as the paper does, and not convergence to an exact self-similar profile.

## Keeping the solution near the profile

The proof works in dynamically rescaled variables. With rates $c_l$, $c_\omega$ and $c_\theta$ the rescaled equations are

$$
\omega_\tau+(c_lx+u)\cdot\nabla\omega=c_\omega\omega+\theta_x,\qquad\theta_\tau+(c_lx+u)\cdot\nabla\theta=c_\theta\theta,
$$

and the normalization fixes the rates by the solution at the origin:

$$
c_l=\frac{2\theta_{xx}(0)}{\omega_x(0)},\qquad c_\omega=\frac{c_l}{2}+u_x(0),\qquad c_\theta=c_l+2c_\omega.
$$

In these variables a blowup is a solution that stays near a steady profile for all rescaled times. The profile is approximate: it solves the steady equations up to a small residual $\bar F$, and the perturbation solves

$$
\partial_\tau W=\bar F+\mathcal{L}W+\mathcal{N}(W),
$$

with the linearized operator $\mathcal{L}$ around the profile and the nonlinear terms $\mathcal{N}$.

The operator $\mathcal{L}$ is a transport part with damping plus terms that are nonlocal in the vorticity. Chen and Hou approximate the nonlocal terms by an operator of finite rank: finitely many linear functionals of the vorticity, each multiplied by a fixed function, its range, and three more modes for the quadratic jets of the nonlinear terms at the origin. For each mode $m$ an approximate solution $\hat F_m$ of $\partial_\tau G=\mathcal{L}G$ from its range is part of the data, and the perturbation splits as

$$
W=W_1+\hat W_2,\qquad\hat W_2(\tau)=\sum_m\int_0^\tau a_m(W_1(s),W(s))\thinspace\hat F_m(\tau-s)\thinspace ds,
$$

with functionals of the perturbation as the coefficients $a_m$. Given $W$, this is a linear Volterra equation for $W_1$.

The energy $E_4$ is the largest of sixteen weighted quantities: weighted sup norms of $W_1$ with decaying and growing weights, weighted Hölder seminorms of $W_1$, and six scalars. Each of them solves a transport equation or an ordinary differential equation, and along a characteristic a component with coupling $\mu$ in $E_4$ solves $F'=-dF+B$, with a damping $d$ and a forcing $B$. The velocity estimates bound the nonlocal terms by the energy, and the numerical bounds say that, while $E_4\lt E_\ast$, the forcing of every component is below its damping times $E_\ast$ by a margin:

$$
\mu\lvert B\rvert\le b\le dE_\ast-\lambda E_\ast,\qquad\lambda\gt0.
$$

A continuity argument, Part I, Lemma A.2, then keeps $E_4\lt E_\ast$ for all times. The velocity estimates and the numerical bounds enter the proof at this step.

A bounded energy keeps $\nabla u$ and $\nabla\theta$ bounded. The local theory continues a solution as long as $\int_0^\tau(\lVert\nabla u\rVert_\infty+\lVert\nabla\theta\rVert_\infty)$ stays finite, so the solution is global. It also stays near the profile. On the quadrant the growing weights satisfy $\mu_{g,i}\varphi_{g,i}\ge1/67$, which gives $\lvert W_{1,i}\rvert\le100E_4$, (D.18) gives $\lvert\hat W_{2,i}\rvert\lt100E_\ast$, and the symmetry carries the bound $200E_\ast$ to the upper half-plane.

The last step returns to physical time, by what Part I calls a standard rescaling argument. The closeness gives $c_\omega(\tau)\le\bar c_\omega+100E_\ast$, and $\bar c_\omega+100E_\ast\lt0$ is one of the scalar inequalities. So the amplitude decays exponentially and the physical lifetime is finite:

$$
C_\omega(\tau)=\exp\int_0^\tau c_\omega,\qquad T=\int_0^\infty C_\omega\lt\infty.
$$

Since the profile vorticity exceeds $200E_\ast$ at some point, the physical vorticity satisfies

$$
\lVert\omega_{\mathrm{phys}}(t)\rVert_\infty=C_\omega(\tau)^{-1}\lVert\omega(\tau)\rVert_\infty\ge C_\omega(\tau)^{-1}(\lVert\bar\omega\rVert_\infty-200E_\ast),
$$

which tends to infinity as $t\to T^-$.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). It proves the three propositions of `Statement.lean` and names the theorem of each step.

| Step | Main result |
|---|---|
| Local well-posedness in the half-plane, with the continuation criterion | `wellPosedness`, `exists_admissibleHistory` |
| The finite-rank split $W=W_1+\hat W_2$ | `IsAdmissibleHistory.exists_globalSplit` |
| The sixteen components of $E_4$ along characteristics | `SplitHistory.IsSplit.solvesAlongPaths` |
| The bootstrap $E_4\lt E_\ast$ | `SplitHistory.IsSplit.energy_lt` |
| Global existence and closeness to the profile | `IsAdmissibleHistory.lifeSpan_eq_top`, `IsAdmissibleHistory.staysNearProfile` |
| Theorems 4 and 3 | `finiteRankStability_of_certificates`, `nonlinearStability_of_certificates` |
| Smooth data and the return to physical time | `exists_smooth_data`, `finiteTimeBlowup_of_rescaled`, `finiteTimeBlowup_of_certificates` |

The headline theorems are `nonlinearStability_of_certificates`, `finiteRankStability_of_certificates` and `finiteTimeBlowup_of_certificates` applied to the bundle `Certificates P D B`, which puts the second, the third and the fourth hypothesis together. Theorem 3 is proved from Theorem 4, and so is Theorem 1, so Lean checks these implications as well.

A more detailed mathematical account is in the [proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html).

## Understanding the constants

How much room do the scalar inequalities of Part I, Appendix D.1 leave? Which number decides whether the bootstrap closes, and what changes when one number changes?

[`Interfaces/Constants.lean`](Interfaces/Constants.lean) registers these numbers in our [web of constants](../../Constants/README.md), with the rows of the inequalities as relations between them. Each row with the margin $\lambda E_\ast$ gives an upper limit for the stability rate $\lambda$, and the bootstrap needs one $\lambda\gt0$ that every row allows.

| Quantity | Value | Status |
|---|---|---|
| Threshold $E_\ast$, Part I (5.121) | $5\cdot10^{-6}$ | proved, a definition |
| Top exponent $\alpha_{g,n}$ of the growing weights, Part I (C.4) | $1/3+10^{-8}$ | proved, a definition |
| Spatial rate $\bar c_l$ of the profile, Part I (2.14) | $3.00649798$ | printed |
| Vorticity rate $\bar c_\omega$ of the profile, Part I (2.14) | $-1.02942517$ | printed |
| Strain $\bar u_x(0)$ of the profile, Part I (2.14) | $-2.532674$ | printed |
| Strain of the strain mode at time zero, Part I, Section 5.6.2 | about $-2.5$ | printed |

Lean has no profile here, so every other number has a printed value at best, and every row is a printed relation. The numbers that the paper does not print, such as the mixed derivatives and the residual jets of the profile at the origin and the strain budgets, have the values that the consistency check of [`Interfaces/ScalarConsistency.lean`](Interfaces/ScalarConsistency.lean) chooses. They are recorded as chosen values, and no best value and no margin uses them. The scales $(\mu_{51},\mu_{52},\mu_6,\mu_{62},\mu_7,\mu_8)=(61,15,61,35.88,9.5,4.5)$ and $\mu_5=76$ enter the rows as numerals, because they define the energy $E_4$ itself.

The margins and the limits of the stability rate that the web computes are not certified. A certificate for the numbers of a profile would give them proved values. The far-field rows with their budgets, the weighted inequalities (D.4)-(D.16), the space-time budgets and the Euler bounds are not registered.

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Interfaces/`](Interfaces) | The definitions: the profile, the weights and the energy $E_4$, the finite-rank data, the statements, the hypotheses field by field, and the numbers of the scalar inequalities in the web of constants |
| [`Stream/`](Stream) | The stream function and the velocity in the half-plane |
| [`WellPosedness/`](WellPosedness) | Local well-posedness with the continuation criterion, from the half-plane theory of PDEAtlas |
| [`FiniteRank/`](FiniteRank) | The split $W=W_1+\hat W_2$, the Volterra system for the coefficients, and the vanishing of the jets of $W_1$ at the origin (Part I, Section 4, Lemma 4.7) |
| [`Analysis/`](Analysis) | The sixteen components of $E_4$, the weights, and Lemma A.2 |
| [`Stability/`](Stability) | Each component of $E_4$ along its characteristics (Part I, Section 5), the bootstrap, global existence and the closeness to the profile (Theorems 3 and 4) |
| [`Blowup/`](Blowup) | Smooth data near the profile, the return to physical time, finite energy (Theorem 1) |
| [`Statement.lean`](Statement.lean) | The three theorems as propositions |
| [`Outline.lean`](Outline.lean) | Their proofs, with the theorem of each step |

Every module starts with a docstring in the same order: the question it answers, the idea, the main results with their scope, the relations to other modules, and what stays open.

This library is part of plain `lake build`. To build this part of the library:

`lake build BoussinesqBoundaryBlowup`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.5.pdf)
- [What the boundary blowup assumes](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/boundary-blowup.html)
- [Level 6.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.5.html)
- [The same argument in a cylinder: 3D axisymmetric Euler](../../EulerBlowup/Boundary/README.md)
- Previous level: the Euler equations, [with a force](../../EulerBlowup/README.md), [without a force](../../Euler/README.md) and [on the torus](../../Euler/Torus/README.md)
- [Next level: the forced Navier–Stokes equations](../../NavierStokes/README.md)
