# What has to be loosened in the unforced Navier–Stokes problem to get a blowup theorem

This folder looks at how far the forced blowup of [level 7](../README.md) is from a blowup without a force. Level 7 is a blowup with a force, Theorem 1.1 of the Navier–Stokes paper. For the unforced problem a blowup is claimed by Alpöge and Buckmaster (2026), and their Lean package is [level 9](../Unforced/README.md). The claim is not checked, because its certificate is not released, and nothing here settles it.

This folder, the Lake library `NavierStokesRelax`, states what separates the two problems. It also proves blowup theorems, or conditional breakdown theorems, for problems with one hypothesis changed: without the energy bound, with a dissipation of order zero, or in a model equation. The library changes no module of the other libraries. Every theorem is either known mathematics or elementary once the definitions are fixed, and none removes the force from Theorem 1.1.

The folder's headline theorems, which carry the attribute `answers` of [`Questions/Answers.lean`](../../Questions/Answers.lean), answer the questions `force`, `unforced` and `truncation` of [`Questions/NavierStokes.lean`](../../Questions/NavierStokes.lean). The site page [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html) takes these questions one by one.

## What we prove

Below, "a flow of Theorem 1.1" is a triple with `NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`: smooth, started from rest, a solution with the force $f$, with compact support, bounded energy and unbounded speed at time one.

### The gap, as an equivalence

The class `NavierStokesR3.SmoothBlowup` holds smooth flows of bounded energy for $0\le t<T$, without support conditions, whose speed is bounded before $T$ and unbounded near $T$ in some ball. In this class, for every real $\nu$, [`NavierStokesR3.exists_unforced_blowup_iff`](Gap.lean#L582) proves that the following are equivalent:

- **An unforced blowup.** There are fields of the class with force zero.
- **A forced blowup from rest whose force stops.** There is a flow of the class that starts at rest, with a force that is smooth on space-time and vanishes at all times outside an interval $[t_0,t_1]$ with $0<t_0<t_1<T$.

Both directions are one step and hold flow by flow (`NavierStokesR3.SmoothBlowup.start`, `NavierStokesR3.SmoothBlowup.later`). They are the content, and the equivalence of the two existence statements adds nothing to them. For $\nu>0$ no instance of either side is known, and the equivalence does not decide either. The force of the second side is only required to be smooth and to stop. It is not asked to have compact support in space or to decay, so the second side is not the statement of Theorem 1.1 with a force that stops. Every flow of Theorem 1.1 is in the class, with its force (`NavierStokesR3.BlowupAt.smoothBlowup`, `exists_smoothBlowup`).

### How small can the force be?

Rescaled copies of one flow of Theorem 1.1 give existence statements about the size of the force, in the mixed norms $L^p_tL^q_x$ (defined in [`MixedNorm.lean`](MixedNorm.lean)):

- **Supercritical norms.** For each $\nu>0$ and each prescribed finite collection of mixed norms with $2/p+3/q>3$, there is a flow of Theorem 1.1, with singular time one, whose force is as small as wanted in these norms (`NavierStokesR3.exists_small_force_supercritical`).
- **Critical norms.** Each norm with $2/p+3/q=3$ keeps its own value under this compression, while the supercritical norms, the energy and the compact set of the copies shrink (`exists_force_critical`).
- **Subcritical norms.** For $2/p+3/q<3$ a separate dilation makes the force small in these norms, with its derivatives up to a prescribed order, at a late singular time (`exists_small_force_subcritical`).

### What every flow of Theorem 1.1 must do

- **No solution from a later time.** For $\nu>0$ and $0\le T<1$, the remaining force minus any smooth gradient has no global smooth solution of bounded energy from the velocity at time $T$ (`NavierStokesR3.ProblemStatement.CandidateProperties.no_solution_later`).
- **The force is not a gradient.** For $\nu>0$ it is not a gradient on $[0,1)\times\mathbb{R}^3$ (`force_not_gradient`).
- **A local equivalence.** Near a singular point, the flow is an unforced local singularity if and only if the force is a gradient there (`CandidateProperties.localSingularity_iff`). No instance of either side is known.
- **Positive work.** For $\nu\ge0$ the force does positive work at some time before every time at which the flow is not at rest (`CandidateProperties.exists_work_pos_before`).
- **Moments.** The force has mean zero, and

  $$
  \int(x_if_j+x_jf_i)\thinspace dx=-2\int u_iu_j\thinspace dx-2\delta_{ij}\int p\thinspace dx
  $$

  (`NavierStokesR3.CompactFlow.integral_force`, `tensor_virial`).

### Without a force, with one hypothesis changed

- **A dissipation of order zero.** The Euler equations with the linear damping $\kappa u$, from the positive multiples $cu_0$ of the datum $u_0$ of [level 6](../../Euler/README.md). With $T^\ast$ the Euler lifespan of $u_0$, the lifespan in the Sobolev class of that level is finite exactly when $\kappa T^\ast<c$, and a global solution exists otherwise (`Euler.exists_dampedEuler_family`).
- **Infinite energy, linear in space.** Velocities $u=M(t)x$ give unforced flows that blow up, at every viscosity (`NavierStokesR3.LinearFlow.fromRest_blowup`, `miller_blowup`).
- **Infinite energy, constant in space.** The velocity $u=g(t)$, driven by the pressure, gives an unforced blowup from rest at every viscosity (`NavierStokesR3.UniformFlow.ramp_blowup`).

### Model equations

- **The dyadic model** with dissipation degree below $1/3$: a conditional breakdown after Cheskidov, with the criterion in the weight $1-2\alpha$ (`NavierStokes.Dyadic.IsSolution.lt_lifespanBound`, `IsSolution.lt_lifespanBound_of_shell`, `IsSolution.exists_shell_lt`, `exists_regular_of_index_ge`). With a force, the premises have the instances `exists_forced_above_threshold`, and by `exists_stationary_above_threshold` the weight condition cannot be weakened to $s\ge1/3$.
- **The cheap Navier–Stokes equation** of Montgomery-Smith, in Fourier variables (`NavierStokes.CheapNS.exists_datum_blowup_euclidean`).
- **The complex viscous Burgers equation**, with blowup at a prescribed time (`NavierStokes.ComplexBurgers.exists_blowup`).

## Comparison with the literature

The forced blowup is Theorem 1.1 of OpenAI, *Finite time blowup for Navier–Stokes*, 2026 ([PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)), and the damped Euler statement transforms Theorem 1.1 of OpenAI, *Finite time blowup for the Euler equation* ([PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)). The relation between damped and undamped Euler flows is in D. Chae, *Incompressible Euler equations: the blow-up problem and related results* (arXiv:math/0703405, Section 4.5). It is not a new remark. The dyadic model is that of Katz and Pavlović and of A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*, Trans. Amer. Math. Soc. 360 (2008), 5101–5120 (arXiv:math/0601074). The proof of the Lyapunov inequality follows his, with Young's inequality on each shell in place of his Lemma 5.1 and finite partial sums in place of his series. The cheap equation is from S. Montgomery-Smith, *Finite time blow up for a Navier-Stokes like equation*, Proc. Amer. Math. Soc. 129 (2001), 3025–3029 (arXiv:math/9911223). The family `miller_blowup` is the one of E. Miller, *Finite-time blowup for smooth solutions of the Navier–Stokes equations on the whole space with linear growth at infinity* (arXiv:2103.12237). The complex Burgers flow comes from the transformation of Cole and Hopf.

### What the statements do not cover

- No unforced smooth finite-energy blowup of the Navier–Stokes equations ($\nu>0$) on $\mathbb{R}^3$ is proved. No theorem here removes the force from Theorem 1.1. The theorems on the linear and uniform flows are statements about the unforced equations, with infinite energy.
- No lower bound for a norm of the force in terms of the viscosity is proved in this folder. The library `NavierStokesRegularity` has one for the norm of $L^2((0,1)\times\mathbb{R}^3)$ (`NavierStokesR3.Regularity.candidate_forceL2Sq_gt`). That a force which is small in a critical norm has a global solution is known on paper and is not formalized, because the repository has no existence theory for the forced equations.
- That the force of a flow with compactly supported velocity and pressure is a gradient on no time slab on which the flow is not at rest (for $\nu>0$) needs analyticity in space and is not formalized. In Lean this is proved only after a time of rest.
- The two sides of `localSingularity_iff` and of `exists_unforced_blowup_iff` have no proved instance (for $\nu>0$).
- The model statements are about models. The dyadic theorems about the model without force are conditional on the existence of a solution, which is known on paper for $\nu>0$ and $\alpha>0$. With a force, explicit solutions are constructed, on a short interval (`exists_forced_solution`) and stationary for all time (`exists_stationary_solution`). The cheap equation is posed on the Fourier side, and no function space is formalized. The damped Euler statement inherits the form of level 6: it is about the gradient and the vorticity in the Sobolev class of that level.
- No sharpness is claimed for the constants, thresholds and time bounds of the dyadic model, of the cheap equation and of the moment inequality.

## Switching a force on and off

What exactly separates a forced blowup from rest from an unforced one? Take a smooth flow of bounded energy whose speed becomes unbounded at a time $T$, and suppose that it has no force. Multiply its velocity and its pressure by a smooth function $c$ of time that is $0$ at first and $1$ from some time before $T$ on. The product starts from rest and is the old flow near $T$, so it blows up at $T$ as well. It solves the equations with the force that it leaves over in the momentum equation,

$$
c\thinspace f+c'u+(c^2-c)(u\cdot\nabla)u,
$$

with $f=0$ here. This force is zero while $c$ is $0$ and while it is $1$, so it acts only during the window in which $c$ rises. In the other direction, if the force of a flow from rest vanishes from a time $t_1<T$ on, the flow read from $t_1$ on is an unforced flow that starts from the velocity reached at $t_1$ and blows up after the time $T-t_1$.

So in this class one condition on the force separates a forced blowup from rest from an unforced one: that the force stops before the singular time. A gradient $\nabla\psi$ in the force is absorbed by the pressure $p-\psi$, so only the part of the force that is not a gradient matters. If the force of a flow of Theorem 1.1 were a gradient from a time $T<1$ on, the velocity at time $T$ would be a smooth compactly supported datum without a global smooth solution of bounded energy for the unforced equations (`no_solution_of_force_eq_gradient`, `unforced_breakdown_of_force_eq_zero`). This is the formal statement of switching the force off before the singular time. For $\nu>0$ its premise contradicts the compact support of the flow on paper, so it covers no flow of this class. In Lean, for $\nu>0$, the force is not a gradient on all of $[0,1)\times\mathbb{R}^3$, since a fluid at rest that feels no force stays at rest.

The size of the force is a question of scaling. If $(u,p)$ solves the equations with force $f$, then for every $l>0$ the fields $lu(l^2t,lx)$ and $l^2p(l^2t,lx)$ solve them, at the same viscosity, with the force $l^3f(l^2t,lx)$, and its mixed norm is

$$
\lVert l^3f(l^2t,lx)\rVert_{L^p_tL^q_x}=l^{3-2/p-3/q}\lVert f\rVert_{L^p_tL^q_x}.
$$

The sign of the exponent decides whether a compressed copy has a smaller force. The force is not small pointwise, though: the supremum of the compressed force is $l^3$ times that of the force.

The model equations relax the equations themselves. The dyadic model replaces the velocity by the sizes $a_j(t)$ of its shells, with shell ratio $\lambda>1$, dissipation degree $\alpha$ and a force $g_j$:

$$
a_j'=-\nu\lambda^{2\alpha j}a_j+\lambda^ja_{j-1}^2-\lambda^{j+1}a_ja_{j+1}+g_j,\qquad a_{-1}=0.
$$

For nonnegative shells the nonlinear terms move energy from each shell to the next. An energy with growing weights then grows at least like its own power $3/2$, up to a constant loss from the dissipation, and above a threshold it cannot exist beyond an explicit time.

## Navigating the formalization

| Module | Content | Main theorems |
|---|---|---|
| [`Gap.lean`](Gap.lean) | An unforced blowup is a forced blowup from rest whose force stops | `NavierStokesR3.exists_unforced_blowup_iff`, `NavierStokesR3.SmoothBlowup.start`, `NavierStokesR3.SmoothBlowup.later`, `exists_smoothBlowup` |
| [`Scaling.lean`](Scaling.lean) | The size of the force of a forced blowup under parabolic scaling | `NavierStokesR3.exists_small_force_supercritical`, `exists_force_critical`, `exists_small_force_subcritical`, `mixedNorm_Ioo_pos` |
| [`MixedNorm.lean`](MixedNorm.lean) | Mixed Lebesgue norms and their scaling | `MeasureTheory.mixedNorm`, `mixedNorm_smul_comp_smul_add` |
| [`Reduction.lean`](Reduction.lean) | A flow of Theorem 1.1 from an intermediate time, and what "the force is switched off" means | `NavierStokesR3.ProblemStatement.CandidateProperties.no_solution_later`, `force_not_gradient`, `not_gradient_of_rest`, `unforced_breakdown_of_force_eq_zero`, `NavierStokesR3.Reduction.eq_on_Icc`, `exists_singular_point`, `localSingularity_iff` |
| [`Work.lean`](Work.lean) | The work of the force of a flow of Theorem 1.1 | `NavierStokesR3.ProblemStatement.CandidateProperties.exists_work_pos_before`, `gauge`, `sqrt_energy_le_gauge` |
| [`Moments.lean`](Moments.lean) | Moment identities for the force of a compactly supported flow | `NavierStokesR3.CompactFlow.moment_identity`, `integral_force`, `tensor_virial`, `energy_tensor_of_force_eq_zero`, `energy_tensor_of_force_eq_gradient`, `sq_anisotropy_le`, `NavierStokesR3.ProblemStatement.CandidateProperties.compactFlow` |
| [`DampedEuler.lean`](DampedEuler.lean) | Euler equations with linear damping: a dissipation of order zero | `Euler.exists_dampedEuler_family`, `Euler.EulerSingularity.damped_blowup`, `Euler.EulerSingularity.damped_global` |
| [`Dyadic/Breakdown.lean`](Dyadic/Breakdown.lean) | The dyadic model: breakdown of weighted sup bounds for large nonnegative data | `NavierStokes.Dyadic.IsSolution.lt_lifespanBound`, `lt_lifespanBound_of_shell`, `exists_shell_lt`, `NavierStokes.Dyadic.exists_forced_above_threshold`, `NavierStokes.Dyadic.exists_stationary_above_threshold`, `NavierStokes.Dyadic.div_le_threshold` |
| [`Dyadic/Lyapunov.lean`](Dyadic/Lyapunov.lean) | The dyadic model: the Lyapunov function of Cheskidov | `NavierStokes.Dyadic.lyap`, `lyapunov_ineq`, `lt_horizon_of_integral` |
| [`Dyadic/SmallData.lean`](Dyadic/SmallData.lean) | The dyadic model: small data keep a weighted sup bound | `NavierStokes.Dyadic.exists_regular_of_index_ge`, `exists_bounded_norm_integral` |
| [`Dyadic/Basic.lean`](Dyadic/Basic.lean) | The dyadic model: solutions and positivity | `NavierStokes.Dyadic.IsSolution.shift`, `NavierStokes.Dyadic.exists_forced_solution` |
| [`CheapNS.lean`](CheapNS.lean) | Blowup for the cheap Navier–Stokes equation, in Fourier variables | `NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top` |
| [`CheapNSLeast.lean`](CheapNSLeast.lean) | The least solution of the cheap Navier–Stokes equation in Fourier variables | `NavierStokes.CheapNS.exists_datum_blowup_euclidean`, `datum_blowup` |
| [`LConvolution.lean`](LConvolution.lean) | Convolution of functions with values in $[0,\infty]$: monotonicity, supports, integrals | `MeasureTheory.lconvolution_mono`, `mul_lconvolution_le`, `support_lconvolution_subset`, `lintegral_lconvolution`, `dyadicConv`, `measurable_dyadicConv`, `lintegral_dyadicConv` |
| [`LinearFlow.lean`](LinearFlow.lean) | Velocities that are linear in space: unforced flows that blow up, without finite energy | `NavierStokesR3.LinearFlow.fromRest_blowup`, `fromRest_fails`, `miller_blowup`, `not_unique`, `strain_instance` |
| [`UniformFlow.lean`](UniformFlow.lean) | Velocities that are constant in space: an unforced blowup from rest, driven by the pressure | `NavierStokesR3.UniformFlow.ramp_blowup`, `ramp_fails`, `ramp_periodic` |
| [`ComplexBurgers.lean`](ComplexBurgers.lean) | Complex-valued viscous Burgers equation: blowup at a prescribed time | `NavierStokes.ComplexBurgers.exists_blowup`, `blowup_sol`, `integral_norm_sol_sq` |

The modules import modules of `NavierStokes`, `NavierStokesRobustness` and `Euler`, and change none of them.

To build this part of the library:

`lake build NavierStokesRelax`

Every theorem of the library depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Further reading

- [The forced blowup of level 7](../README.md)
- [The unforced problem of level 9, after Alpöge and Buckmaster](../Unforced/README.md)
- [How far is the forced blowup from a blowup without a force?](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#unforced)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-relax)
- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
