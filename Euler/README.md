# Level 6: The Euler equations without a force, on ℝ³

The forced theorems of level 5 and of this level build their own force. Can a smooth solution blow up with no force at all? Without a force, the incompressible Euler equations on $\mathbb R^3$ are

$$
\partial_t u+(u\cdot\nabla)u+\nabla p=0,\qquad \mathrm{div}\thinspace u=0.
$$

OpenAI's theorem gives a smooth, compactly supported, divergence-free initial velocity whose smooth solution stops existing at a finite time $T^\ast$, with an unbounded gradient and an infinite time integral of the vorticity. It is an existence statement about one constructed datum.

It's an analytic proof. It builds a sequence of exact solutions, each the previous one plus a wave packet of higher frequency that the previous one amplifies, and passes to the limit of their initial data. Why insist on exact solutions? Every stage is the background of the next one. Craik and Criminale constructed exact waves on affine background flows, and Fabijonas and Holm proposed iterated superpositions of such waves. Le Dizès and Leblanc showed that these generally satisfy the equations only along a single trajectory, which rules them out as backgrounds. The paper corrects each packet to an exact smooth Euler solution and shows that its new gradient can amplify the next packet.

Level 6 has two more Lean proofs of blowup for the Euler equations, each a different theorem with a different proof. The blowup with a force is in [`EulerBlowup/`](../EulerBlowup/README.md). The blowup without a force on the torus, by Alpöge, Buckmaster and Coiculescu, is in [`Torus/`](Torus/README.md), inside this folder, as the library `EulerTorus`. It imports no module of the proof described here. The [page of level 6](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html#comparison) sets the three side by side.

## What we prove

The comparator statement [`Euler.exists_compact_smooth_euler_singularity`](../ComparatorChallenges/Euler.lean#L170) has no hypotheses. It gives an initial velocity $u_0$, a time $T^\ast$, a velocity $v$ and a pressure $p$ with the following properties:

- **The datum.** $u_0$ is smooth, divergence-free, compactly supported and not zero. Every derivative of $u_0$ decays faster than any power of $1+\lvert x\rvert$.
- **The time.** $0<T^\ast\le1$.
- **A solution up to the lifespan.** $(v,p)$ solves the Euler equations from $u_0$ on $[0,T^\ast)$ in an all-order Sobolev class. In this class $v(\cdot,t)$ is smooth, and $v$ has a time derivative in the $L^2$ sense at every time in $(0,T^\ast)$. Both have every spatial derivative in $L^2$, continuous in time. The pressure is differentiable in space, and the momentum equation holds with this time derivative for $0<t<T^\ast$. The energy $\int\lvert v(x,t)\rvert^2\thinspace dx$ is bounded on $[0,T^\ast)$.
- **The lifespan.** For $T>0$, a solution from $u_0$ in this class exists on the closed interval $[0,T]$ exactly when $T<T^\ast$.
- **Before the lifespan.** For every $T$ in $(0,T^\ast)$, the $C^1$ norm $\sup\lvert v\rvert+\sup\lvert\nabla v\rvert$ is bounded on $[0,T]$, and the integral over $[0,T]$ of the supremum of the vorticity is finite.
- **At the lifespan.** The $C^1$ norm of $v(\cdot,t)$ has limit superior infinity as $t$ increases to $T^\ast$, and

  $$
  \int_0^{T^\ast}\lVert\mathrm{curl}\thinspace v(t)\rVert_{L^\infty}\thinspace dt=\infty.
  $$

- **No global solution.** There is no smooth solution from $u_0$ on $\mathbb R^3\times[0,\infty)$ that is square-integrable at every time with bounded energy.

The statement file imports only Mathlib. It also states the last property alone, as [`Euler.euler_breakdown_R3`](../ComparatorChallenges/Euler.lean#L85), which the library proves [here](Comparator/Solution.lean#L51). The library proves the full statement as [`Euler.exists_compact_smooth_euler_singularity`](Comparator/Solution.lean#L71).

Behind it stands [`EulerPacketInduction.initialDatum_blowup`](Outline.lean#L290), Theorem 1.1 for the constructed datum: the datum is smooth, compactly supported, divergence-free and not zero, its lifespan satisfies $0<T^\ast\le1$, a smooth solution with scalar pressure exists on $[0,T]$ exactly when $0<T<T^\ast$, and at $T^\ast$ both conclusions of the paper hold.

A second theorem, [`Euler.exists_compact_smooth_euler_gradient_blowup`](Comparator/Solution.lean#L105), states the gradient form of the singularity: for the same datum, $\sup\lvert\nabla v\rvert$ is bounded on every $[0,T]$ with $T<T^\ast$ and has limit superior infinity at $T^\ast$. So the velocity gradient by itself blows up, not only the sum in the $C^1$ norm.

## Comparison with the original result

Our starting point is Theorem 1.1 of:

OpenAI, *Finite time blowup for the Euler equation*, 2026. [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).

The Lean proof comes from OpenAI's repository [*NavierStokesAndEuler*](https://github.com/openai/NavierStokesAndEuler), and it was moved here onto PDEAtlas and SymLean. The record of that project, [`NavierStokesAndEuler.yaml`](../ComparatorChallenges/NavierStokesAndEuler.yaml), gives its review status as self-assessed.

Write $T^\ast(u_0)$ for the maximal lifespan of the smooth Euler solution from $u_0$. Theorem 1.1 (page 1) says that there is a smooth, compactly supported, divergence-free $u_0$ on $\mathbb R^3$ with $0<T^\ast(u_0)<\infty$, whose solution satisfies

$$
\limsup_{t\to T^\ast}\lVert\nabla u(t)\rVert_{L^\infty}=\infty,\qquad \int_0^{T^\ast}\lVert\mathrm{curl}\thinspace u(t)\rVert_{L^\infty}\thinspace dt=\infty.
$$

How does the Lean statement relate to it? It has the two conclusions of the theorem, the first for the $C^1$ norm, in a named class of solutions. It adds $T^\ast\le1$, the bound on the energy, the bounds before $T^\ast$ and the property **No global solution**. That last property is not in the paper, whose theorem is about the maximal solution. It follows because the vorticity of that solution stays in one ball: a global solution of the wider class would agree with it before $T^\ast$ and would then have a bounded vorticity there, against the divergent integral.

The first conclusion in the form of the paper, for the supremum of $\lvert\nabla v\rvert$ alone, is the separate theorem above. It also follows from the two clauses on the vorticity integral, by an argument on paper. Since $\lvert\mathrm{curl}\thinspace v\rvert\le2\sqrt3\thinspace\lvert\nabla v\rvert$, if $\sup\lvert\nabla v\rvert$ stayed bounded near $T^\ast$, the integral of the supremum of the vorticity, finite up to every earlier time, would be finite up to $T^\ast$.

The comparator statement was written for this project from the Navier–Stokes definitions of Formal Conjectures, with zero viscosity and zero force. It keeps their decay of the initial data, joint smoothness, square integrability and uniform energy bound. The lifespan is maximal in the all-order Sobolev class of the statement, and the property **No global solution** keeps nonexistence in the broader global class as well.

The outline of the proof also cites:

- F. Zheng, *Finite-time blowup of the Euler equation without forcing*, [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1), the same construction, reorganized.
- J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, [Comm. Math. Phys. 94 (1984), 61–66](https://doi.org/10.1007/BF01212349), for the continuation criterion.
- T. Kato, *Nonstationary flows of viscous and ideal fluids in R³*, [J. Funct. Anal. 9 (1972), 296–305](https://doi.org/10.1016/0022-1236(72)90003-1), for local existence.
- A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class of exact solutions of the Navier–Stokes equations*, [Proc. R. Soc. Lond. A 406 (1986), 13–26](https://doi.org/10.1098/rspa.1986.0061).
- B. R. Fabijonas and D. D. Holm, *Multi-frequency Craik–Criminale solutions of the Navier–Stokes equations*, [arXiv:nlin/0304049v2](https://arxiv.org/abs/nlin/0304049v2).
- S. Le Dizès and S. Leblanc, *Note on ‘Multi-frequency Craik–Criminale solutions of the Navier–Stokes equations’ by B. R. Fabijonas and D. D. Holm*, [J. Fluid Mech. 550 (2006), 43–50](https://doi.org/10.1017/S0022112005007949).
- A. Lifschitz and E. Hameiri, *Local stability conditions in fluid dynamics*, [Phys. Fluids A 3 (1991), 2644–2651](https://doi.org/10.1063/1.858153), and S. Friedlander and M. M. Vishik, *Instability criteria for the flow of an inviscid incompressible fluid*, [Phys. Rev. Lett. 66 (1991), 2204–2206](https://doi.org/10.1103/PhysRevLett.66.2204), for the leading equations of a packet.
- D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform* $C^{1,1/2-\epsilon}\cap L^2$ *force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1), where a vorticity layer amplifies a more localized layer in a forced construction.

## Packets that grow in the shear of the last one

We start from a smooth odd solution of the Euler equations, the parent, and add a wave packet of high frequency near the origin. Along the particle trajectories of the parent, the phase gradient $m$ of the packet and its velocity amplitude $w$ obey the linear system (2.4),

$$
\dot m=-M^{\mathsf T}m,\qquad \dot w=-Mw+\frac{2\thinspace(m\cdot Mw)}{\lvert m\rvert^2}\thinspace m,
$$

where $M$ is the gradient of the parent. These are the leading equations that Lifschitz and Hameiri and Friedlander and Vishik studied. The parents are odd, so the origin is a fixed trajectory, and there the gradient of the parent contains a rank-one shear $h\thinspace qp^{\mathsf T}$ that rotates $m$ and amplifies $w$.

How much does it amplify? In the paper the growth is first shown for an ideal system, (4.20): its velocity component $V_\lambda$, which starts at 1, grows by at least the factor

$$
\exp\Big(\frac{b_0}{\sqrt\beta}\Big)
$$

with a positive constant $b_0$ (equation (4.22)). Here $\beta$ is a small ratio of two entries of the gradient at the origin of the flow before the parent. Lean has $b_0=1/4$. Its statement, in [`exists_geometry`](Amplification.lean#L379), is a lower bound, with the factor $\exp(1/(4\sqrt\beta))$, for the size of the packet at the target time, the product of the lengths of its wave vector and of its velocity amplitude. At the target time the directions of $m$ and of the amplitude form a frame of the same kind for the next packet, and the amplitude of the packet is chosen so that its leading gradient there is the next shear.

To build one packet, we treat its phase as an independent angle and expand its velocity in inverse powers of the frequency $k$. Two solution operators, for the part that does not depend on the angle and for the part that does, cancel the coefficients one order at a time. A last correction that vanishes at time zero removes the remaining error. The result is an exact solution whose gradient and pressure Hessian are those of the parent plus rank-one increments and small errors.

We choose the scales so that the exponentially small factor of the history comparison (4.12) outweighs the bounds of the parent and the derivatives that the frequencies introduce. Then the initial increments are summable in every Sobolev norm, while the central gradients tend to infinity. The initial data converge to a smooth, compactly supported, divergence-free datum $u_0$. If its solution existed on the whole interval of the construction, which contains every target time, stability would keep it close to every stage up to its target time, against the growing gradients. So $T^\ast(u_0)$ is finite. A bounded gradient near $T^\ast$, or a finite vorticity integral, would continue the solution past $T^\ast$. This is the continuation argument of Beale, Kato and Majda, which the paper proves in §6.3 and Lean proves here. The [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-openai-euler/viewer/index.html) tells the idea in full.

## How the proof is organized

[`Outline.lean`](Outline.lean) follows the order of the paper in six steps, and proves Theorem 1.1 for the constructed datum as [`EulerPacketInduction.initialDatum_blowup`](Outline.lean#L290).

| Step | Paper | Main results |
|---|---|---|
| One packet over a parent: the two solution operators of [`Mean.lean`](Mean.lean) and [`Transverse.lean`](Transverse.lean), the last correction, and the exact solution with its gradient and pressure Hessian | §3, Lemma 3.3, Proposition 3.1 | [`exists_inviscid_correction`](Correction.lean#L184), [`joined_uniform_child`](Packets.lean#L294) |
| Amplification: the size of the packet at the target time, and the frame for the next packet | §4, Proposition 4.1 | [`exists_geometry`](Amplification.lean#L379), [`next_frame`](Amplification.lean#L327) |
| The iteration: the scales, one stage from the previous one by the two steps above, and central gradients that tend to infinity | §5 | [`exists_scales`](Construction/Scales.lean#L221), [`Stage.successor`](Construction.lean#L143), [`packets_gradient_atTop`](Construction.lean#L207) |
| The limiting datum: the initial velocities converge in every $H^s$ to a datum supported in the closed ball of radius 2 | §6.1 | [`tendsto_derivativeSum_sub_initialDatum`](Breakdown.lean#L155), [`initialDatum`](Breakdown.lean#L151) |
| Breakdown: no solution from the limit lives on the whole interval of the construction, so the lifespan is finite and at most its length | §6.2 | [`initialDatum_no_base`](Breakdown.lean#L172), [`lifespan_le_base`](Breakdown.lean#L211) |
| The lifespan: the gradient is unbounded at $T^\ast$, and a logarithmic bound for the gradient by the vorticity makes the vorticity integral diverge | §6.3 | [`maximalGradientNorm_limsup`](Breakdown/C1Limsup.lean#L71), [`logarithmic_gradient_bound`](LocalTheory/Continuation/BKM/Basic.lean#L180), [`vorticity_lintegral_eq_top`](LocalTheory/Continuation/BKM/Basic.lean#L311) |

The [notes of the proof graph](https://lean-dojo.github.io/BlowupZoo/proofs/openai-euler/notes.html) follow the proof step by step, down to the Lean declarations of each step.

Three steps are proved in two ways: the viscous correction of Lemma 3.3 without heat maximal regularity, the scalar estimates of §4.4 and §4.5 in one normal form, and Lemma 3.2 with forms that do not contain the pressure Hessian. The route of the paper for them is kept in [`Original/`](Original/README.md), the library `EulerOriginal`, which is built only on request.

## Certified computation

The proof is analytic. Outside `Original/` a few elementary bounds are proved with the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean), such as $e^x\le2$ on $[0,1/2]$ in [`integral_absorb`](Amplification/Frame/RaySystem.lean#L82). SymLean's `cas` tactic proves derivatives and algebraic identities of explicit expressions, such as the quotient derivative inside the arctangent profile in [`profile_hasDerivAt`](Analysis/Gevrey/PeriodicProfile.lean#L80).

The folder also uses one certified constant of [`Core/Numerics/CertifiedBounds.lean`](../Core/Numerics/CertifiedBounds.lean). The theorem [`euler_reduction_integral_lower`](../Core/Numerics/CertifiedBounds.lean#L35), proved with the `interval` tactic of [FloatLib](https://github.com/lean-dojo/FloatLib), bounds the integral of $(256/257)/\cosh^2(\sqrt2\thinspace t)$ over $[0,1]$ from below:

$$
0.6257391613<\frac{256}{257}\cdot\frac{\tanh\sqrt2}{\sqrt2}.
$$

With the Sturm comparison of the normal form, [`scalarODE_slope_uniform_lower_rational`](Amplification/Growth/NormalForm.lean#L831) turns it into the bound

$$
V_\lambda\ge0.6257391613\thinspace(1+\lambda)\thinspace V_0
$$

of (4.26) after scaled time one.

## Understanding the constants

The paper writes absolute constants where Lean has values. Which values, and how do they depend on one another? In [`Constants.lean`](Constants.lean) we register them in our [web of constants](../Constants/README.md), with the theorems that link them:

| Quantity | Value in Lean |
|---|---|
| The lifespan $T^\ast$ | at most 1, through the packet horizons and $S_{\mathrm{base}}\le1$ |
| The base horizon $S_{\mathrm{base}}=6J^2x_0^{-498}$ | at most 1 |
| The radius of a ball that holds the datum | 2 |
| The exponent $b_0$ of the growth (4.22) | $1/4$ |
| The exponent $b$ of the early suppression (4.12) | $1/4$ |
| The size ratio $C$ of Claim 3 of Proposition 4.1 | $64e^6$ |
| The constant $c$ of (4.26) | $0.6257391613$ |
| The constant of the logarithmic bound (6.7) | $120\sqrt2$ |

The `propagate_constants` command proves the values that follow. Among them is the budget $\delta$ of the stage costs of §5: for the chosen scales, which record $\delta\le1/16$, it proves

$$
\delta\le\frac{18332831}{125\cdot10^{30}}<1.5\cdot10^{-25}.
$$

It also proves that the summed increments fit in the two rooms that (5.5) leaves, with margins 1 and $3/4$ up to $10^{-24}$. The scales themselves come from an existence argument, so $J$, $x_0$ and $S_{\mathrm{base}}$ have no evaluated values beyond their inequalities, and nothing here improves on $T^\ast\le1$. No positive lower bound for $T^\ast$ is proved.

## Navigating the formalization

Start with [`Outline.lean`](Outline.lean). The files `Mean.lean`, `Transverse.lean`, `Correction.lean`, `Packets.lean`, `Amplification.lean`, `Construction.lean` and `Breakdown.lean` each state the main result of one part of the paper, and the folder of the same name holds its proof.

| Folder or file | Contents | Paper |
|---|---|---|
| [`Outline.lean`](Outline.lean) | The six steps and Theorem 1.1 for the constructed datum | §2.3 |
| [`Mean.lean`](Mean.lean), [`Mean/`](Mean) | The solution operator for the angle-independent part | §3.3, Lemma 3.2(a) |
| [`Transverse.lean`](Transverse.lean), [`Transverse/`](Transverse) | The solution operator for the oscillating part | §3.4, Lemma 3.2(b) |
| [`Correction.lean`](Correction.lean), [`Correction/`](Correction) | The correction to an exact solution | §3.6, Lemma 3.3 |
| [`Packets.lean`](Packets.lean), [`Packets/`](Packets) | One wave packet over a parent flow | §3, Proposition 3.1 |
| [`Amplification.lean`](Amplification.lean), [`Amplification/`](Amplification) | Amplification and transfer of the frame | §4, Proposition 4.1 |
| [`Construction.lean`](Construction.lean), [`Construction/`](Construction) | The scales and the iteration | §5 |
| [`Breakdown.lean`](Breakdown.lean), [`Breakdown/`](Breakdown) | The limiting datum and its finite lifespan | §6 |
| [`LocalTheory/`](LocalTheory) | Local existence, stability and continuation for smooth Euler solutions | §5.1, §6.3 |
| [`Analysis/`](Analysis) | General analysis: Sobolev and Gevrey spaces, the heat semigroup, transport, mollification | |
| [`Scaling/`](Scaling) | Rescaling of Euler solutions in space and in time | |
| [`Vorticity/`](Vorticity), [`Compactness/`](Compactness) | The vorticity of the solution stays in one ball; the argument for **No global solution** | |
| [`Comparator/`](Comparator) | The definitions of the statement file and the proof of its two theorems | |
| [`Constants.lean`](Constants.lean) | The numbers of the proof in the [web of constants](../Constants/README.md) | §4–§6 |
| [`Original/`](Original/README.md) | The three steps by the route of the paper, a separate library | |

Two folders are not part of this proof and are libraries of their own: [`Torus/`](Torus/README.md), the blowup without a force on the torus (level 6, library `EulerTorus`), and [`EulerBlowup/Boundary/`](../EulerBlowup/Boundary/README.md), the Euler equations in a cylinder (level 6.5, library `EulerBoundaryBlowup`). Shared lemmas of this proof and of the Navier–Stokes proof are in [`Core/`](../Core/README.md).

To build this part of the library:

`lake build Euler`

The original steps are the library `EulerOriginal`, and the torus proof is the library `EulerTorus`.

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-openai-euler/viewer/index.html): the whole proof for mathematicians, step by step, with the Lean statements in an appendix
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.pdf)
- [Level 6 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html)
- [The entry of the zoo](https://lean-dojo.github.io/BlowupZoo/zoo/euler-unforced.html)
- Previous level: the forced Boussinesq system, [for every buoyancy constant](../BoussinesqBlowup/README.md) and [from an explicit datum](../AffineCore/README.md)
- The other theorems of level 6: [forced Euler](../EulerBlowup/README.md) and [unforced Euler on the torus](Torus/README.md)
- Next level: [the Boussinesq equations in the half-plane](../BoussinesqBlowup/Boundary/README.md) and [the axisymmetric Euler equations in a cylinder](../EulerBlowup/Boundary/README.md)
