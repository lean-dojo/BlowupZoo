# A force that is real-analytic in space before the singular time

Could the forced blowup of level 7 be built with a real-analytic force? Level 7 is a blowup of

$$
\partial_tu+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,\qquad\mathrm{div}\thinspace u=0,\qquad u(0,\cdot)=0,
$$

with a smooth force of compact support (Theorem 1.1 of the Navier–Stokes paper). A force with compact support is real-analytic in space only at the times at which it vanishes. So the question becomes whether the compact supports can be given up in exchange for analyticity, while the blowup is kept.

We answer it here in the space variable. For every positive viscosity we construct a modified smooth finite-energy flow from rest whose speed diverges at the origin at time one, with a globally smooth force that satisfies the decay condition of the Clay statement and has analytic bounds in space on every compact time interval before one (`breakdown_analytic_core`, `breakdown_analytic`). The analytic bounds are uniform on each product of a compact time interval inside $(0,1)$ and a compact set of space. Compact support, analyticity in time and analytic bounds through time one are not asserted. The existence result survives by postprocessing the finished flow, and a redesign of the construction with analytic cutoffs is not attempted and remains open.

So the answer depends on what we're willing to give up. Analyticity in space before the singular time can be had if the compact supports go. With the velocity of a flow of Theorem 1.1 itself it cannot: at $\nu>0$ there is an open interval of times before the singular time at which no smooth pressure gives a force that is real-analytic in space on all of $\mathbb{R}^3$. And for the velocities with gaps no force of the velocity is real-analytic at the singular point.

The question is Hou's third, "Could this blowup be built with a real-analytic force?", which is `analytic` in [`Questions.NavierStokes`](../../Questions/NavierStokes.lean). The folder answers it, its headline theorems carry the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean), and single theorems also bear on the questions `force`, `unforced` and `perturbation`.

## What we prove

"A flow of Theorem 1.1" is a quadruple with `NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`. The main result, [`NavierStokes.AnalyticForce.breakdown_analytic`](Theorem.lean), gives for every $\nu>0$ fields $(u,p,f)$ with the properties `AnalyticBlowup ν`:

- **A smooth blowup from rest.** $(u,p)$ is a smooth flow of bounded energy on $[0,1)$ with the force $f$, from rest, whose speed is bounded on $[0,T']\times\mathbb{R}^3$ for every $T'<1$ and unbounded near time one in a ball.
- **A force of the Clay class.** $f$ is smooth on space-time with every derivative bounded, vanishes at the times $t\leq0$, and satisfies the force condition of the Clay statement, the decay of all derivatives (`NavierStokes.Comparator.ForceConditionDecay`).
- **Analytic in space before the singular time.** At every time $0<t<1$ the functions $u(t,\cdot)$, $p(t,\cdot)$, $f(t,\cdot)$ are real-analytic on $\mathbb{R}^3$, with bounds

  $$
  \lVert D^ku(t,x)\rVert\leq M\thinspace k!\thinspace r^{-k}
  $$

  for the derivatives in space of every order $k$, and the same for $p$ and $f$. The constants are uniform on $[a,b]\times\lbrace\lVert x\rVert\leq R\rbrace$ for all $0<a$, $b<1$ and $R$.
- **No global solution.** The force has no global smooth solution of uniformly bounded energy from rest. With the zero datum, this force satisfies the three clauses of statement (C) of the Clay problem (`AnalyticBlowup.breakdown_R3`, `not_existenceAndSmoothnessRn`).

`breakdown_analytic_core` adds that the velocity is unbounded at the origin faster than the self-similar rate, $\sqrt{1-t}\thinspace\lVert u(t,0)\rVert\to\infty$, that the force is flat at the point $(1,0)$, and that the core is axisymmetric up to a prescribed error: for $T<t<1$ the velocity commutes with the rotations about the vertical axis on the ball $\lVert x\rVert<c\sqrt{1-t}$ up to an error of norm at most $\eta(t)$.

The fields are analytic companions of flows of Theorem 1.1. Every flow of Theorem 1.1, at every real viscosity, has for every positive continuous function $\eta$ on $(0,1)$ an analytic companion whose velocity and pressure differ from the original ones by fields below $\eta$, with their weighted derivatives toward the ends of the time interval (`exists_analyticCompanion`, `SmallAtEnds`). For $\nu>0$ the velocity of a companion is the velocity of every smooth solution of uniformly bounded energy from rest with its force before time one (`AnalyticCompanion.velocity_eq`), and that force has no global smooth solution of uniformly bounded energy from rest (`AnalyticCompanion.no_global_solution`).

`breakdown_companion` is the statement for a flow of Theorem 1.1 with `NavierStokesR3.RefinedProperties`, whose core is exactly axisymmetric and whose velocity at the origin is known. No fields have both the properties `AnalyticBlowup ν` and the properties of Theorem 1.1 (`not_analyticBlowup_of_candidate`).

In the other direction we prove what analyticity cannot do. With the velocity of a flow of Theorem 1.1 at $\nu>0$, there are $0\leq a<b\leq1$ such that for every pressure and force of the same velocity and every time $a<t<b$, the force is not real-analytic in space on $\mathbb{R}^3$ ([`exists_Ioo_not_analyticOnNhd_of_candidate`](Potential.lean)). At a fixed time $0<t<1$, some force of the velocity is real-analytic in space on $\mathbb{R}^3$ if and only if the spatial curl of the force vanishes identically at that time (`IsForce.exists_analyticOnNhd_iff`). For a flow with `NavierStokesR3.RefinedProperties`, a force of its velocity that is real-analytic at $(1,0)$ as a function of $(t,x)$ would make the velocity, with a changed pressure, an unforced local singularity on a backward parabolic cylinder below $(1,0)$ (`localSingularity_of_analyticAt_of_refined`, `breakdown_localSingularity_of_analyticAt`). For the schedules with gaps no smooth pressure and force of the velocity is real-analytic at $(1,0)$ ([`not_analyticAt_of_gaps`](Gaps.lean)).

## Comparison with the original result

Our starting point is Theorem 1.1 of OpenAI, *Finite time blowup for Navier–Stokes*, [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf), with its smooth force of compact support, and statement (C) with the conditions (4) and (5) of C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf). The question of an analytic force is studied in P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions to the 3D Navier–Stokes equations with analytic forcing*, [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2), and in B. Ingimarson, I. Kukavica and Q. Xu, [arXiv:2610.25531v1](https://arxiv.org/abs/2610.25531v1).

The analyticity we prove is in the space variable, on all of $\mathbb{R}^3$, at each fixed time $0<t<1$. Nothing is proved about analyticity in time or jointly in $(t,x)$, and the companion uses a smooth partition of unity in time.

No analyticity is asserted at the times $t\geq1$. There the force of a companion is the force of the flow of Theorem 1.1, which has compact support; the correction is smooth through $t=1$ and vanishes from there on. The constants of the analytic bounds depend on the time interval $[a,b]$ and on the ball, and nothing is proved about them as $b\uparrow1$. The force of the companion is not proved to be non-analytic in time, and not proved to be non-analytic in space at the time one. What is known is weaker: analyticity in time, and analyticity at the times $t\geq1$, are not proved.

The compact supports of Theorem 1.1 are given up. That the companion fields have no compact support at a given time is not stated; the statement is `not_analyticBlowup_of_candidate`. The closeness of a companion to its flow is for the velocity and the pressure, and the forces are not compared in size. The derivatives are controlled toward the ends of the time interval only, on a set of times that depends on the order. The error of axisymmetry on the core is bounded from above, and that it is not zero is not proved. The flows of the statements for every $\nu>0$ come from existence statements, and the widths, the thresholds and the constants are not evaluated. Nothing is proved for the periodic problem.

Constantin, Ignatova and Vicol prove (their Theorem 1.1, at viscosity one, on a parabolic cylinder below the terminal point) that a suitable weak solution that is smooth before the terminal time, exactly axisymmetric on a ball at each time (1.8), and whose angular mean satisfies their bounds (1.7), is regular at the terminal point if its force is bounded in $C^2$ in space uniformly up to the terminal time (1.5) and has analytic bounds in space on compact time intervals (1.6).

Their theorem is not proved here, and neither are its hypotheses on the angular mean (1.7) for any flow, or that the flows here are suitable weak solutions in their sense. The fields of `breakdown_analytic_core` have a force that is smooth with bounded derivatives, their bounds `AnalyticBlowup.bounds` are the bounds (1.6) with the Fréchet derivative of order $k$ in place of the partial derivatives of order $k$, the origin is a singular point at the terminal time, and (1.8) holds up to $\eta(t)$ in the supremum norm on the core. [`Theorem.lean`](Theorem.lean) says which of their hypotheses the fields have in Lean.

The route of replacing every cutoff of the construction by an analytic function is not followed. The profile, the waves and the stage sums of the construction are not changed. No lower bound for the curl of a force is proved in this folder, and no point at which the curl of the force of a flow of Theorem 1.1 is not zero is located. `exists_spatialCurl_ne_zero` gives a time in $(T,1)$ after a time $T$ of rest, by contradiction, and the interval of `exists_Ioo_not_analyticOnNhd` is not located and has no lower bound for its length. No force of a flow of Theorem 1.1 that is real-analytic at $(1,0)$ is exhibited here.

Exclusions at $(1,0)$ are proved in Lean for the velocities that `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` covers. That folder has the lower bound for the curl, for every pressure that gives the velocity the properties of Theorem 1.1, and `not_analyticAt_of_gaps` extends the exclusion to every force in the sense of `IsForce`. They are also proved, for the forces that give the fields with the pressure of the construction the properties of Theorem 1.1, for the schedules of `breakdown_quantitative_curl_of_analyticAt` in [`CurlReduction.lean`](CurlReduction.lean) (`NavierStokesR3.QuantitativeProperties.force_not_analytic`).

The gap hypotheses have not been established for the schedule that the proof of Theorem 1.1 selects. In print, Corollary 2.3 of Constantin, Ignatova and Vicol and Theorem 1 of Ingimarson, Kukavica and Xu exclude such a force for the pressures of their class of solutions, for the construction of the paper, and conditionally on the properties of the construction that the first paper records in its appendix.

## Gaussian averages on time slabs

The companion is built from the finished flow. The time interval $(0,1)$ is cut into slabs by a smooth partition of unity, with bumps $\beta_n$ and wider bumps $w_n$ (`TimePartition.lean`). On each slab the velocity and the pressure are replaced by their Gaussian averages in space $M_\rho$, with one small width $\rho_n$ for each slab: the correction of a field $g$ on slab $n$ is

$$
\beta_n(t)\big(M_{\rho_n}(w_n(t)\thinspace g)-w_n(t)\thinspace g\big),
$$

and the companion velocity and pressure are $u+d$ and $p+q$, with $d$ and $q$ the sums of these corrections over all slabs (`velCorr`, `preCorr`). The new force is the old force plus the correction that the momentum equation then asks for,

$$
\partial_td-\nu\Delta d+\nabla q+(d\cdot\nabla)u+(u\cdot\nabla)d+(d\cdot\nabla)d,
$$

so for $0<t<1$ it is the Navier–Stokes residual of the new fields (`residual_companion`). It is not defined as an average of the old force.

For widths that are small enough the changes are bounded with all derivatives and decay in space. Each $w_n(t)\thinspace g$ is smooth with compact support on space-time, so the correction of slab $n$ is $O(\rho_n)$ in every weighted $C^k$ norm, and a width below a threshold makes its weighted jets small enough for the sum over $n$ to be a decaying field (`exists_admissible`, `decaying_forceCorr`). The Gaussian average commutes with the divergence, so the new velocity is divergence free. Its correction is bounded and at most a constant times $(1+\lVert x\rVert)^{-2}$, so the energy stays bounded, the speed stays bounded before time one, and it stays unbounded near time one (`smoothBlowup_companion`).

On $(0,1)$ the new velocity is a locally finite sum of Gaussian averages of functions with compact support, and Gaussian convolutions of continuous functions with compact support are real-analytic (`analyticOnNhd_integral_gaussian_translate`). This gives the analyticity in space (`analyticOnNhd_velocity`), and Cauchy bounds that are uniform on compact sets give the uniform analytic bounds (`analyticBounds_velocity`).

The blowup survives for simple reasons. The correction of the velocity is bounded, so the origin stays singular. The correction of the force is smooth and vanishes at the times $t>1$, so the force stays flat at $(1,0)$. A velocity within $e$ of a velocity that commutes with a rotation at a point commutes with that rotation at the point up to $2e$, which gives the core.

For $\nu>0$, uniqueness before the singular time also holds without compact support, by a whole-space comparison with a bounded reference flow (`uniqueness_on_Icc`, `velocity_eq_of_smoothBlowup`), so the velocity of the companion is the velocity of every smooth solution of uniformly bounded energy from rest with its force. A global smooth solution would be continuous up to time one, and the speed of the companion is unbounded near time one, so there is none.

The exclusions go through the curl. For $0<t<1$ the curl of the force of a velocity does not depend on the pressure. A force on $[T,1)\times\mathbb{R}^3$ from a time of rest $T$ is not the gradient of a smooth function, so its curl is not zero at some time in $(T,1)$. If some force of the velocity were real-analytic in space on $\mathbb{R}^3$ at that time, its curl would be real-analytic, equal to the curl of a force with compact support, and hence zero. By continuity this happens on an open interval of times. If instead some force were real-analytic at $(1,0)$ and the curl of the force flat there, the curl would vanish on a backward parabolic cylinder below $(1,0)$, where the force is then the gradient of its potential

$$
\phi(t,x)=\int_0^1\langle f(t,sx),x\rangle\thinspace ds,
$$

and the velocity with the pressure $p-\phi$ solves the equations without force there (`localSingularity_of_analyticAt`).

## How the proof is organized

The main entry point is [`Theorem.lean`](Theorem.lean), where the analytic blowup is assembled.

| Step | Main result |
|---|---|
| A partition of unity of the time interval $(0,1)$ | `hasSum_bump` |
| Gaussian averages in space and their errors | `mollify`, `weighted_mollify_sub_le` |
| Small widths are admissible | `exists_admissible` |
| The companion is a smooth blowup | `smoothBlowup_companion` |
| The companion fields are analytic in space | `analyticOnNhd_velocity`, `analyticOnNhd_force` |
| Analytic bounds uniform on compact sets of times | `analyticBounds_velocity`, `analyticBounds_force` |
| The companion force is in the Clay class | `forceConditionDecay_companion` |
| Uniqueness and no global solution without compact support | `uniqueness_on_Icc`, `no_global_solution_of_smoothBlowup` |
| The analytic blowup | `breakdown_analytic`, `breakdown_analytic_core` |
| No force analytic in space on an interval of times | `exists_Ioo_not_analyticOnNhd_of_candidate` |
| No force analytic at $(1,0)$ for schedules with gaps | `not_analyticAt_of_gaps` |

[`Relations.lean`](Relations.lean) relates the statements to earlier ones, mostly with the command `recovers` of `Questions.Answers`, which proves the statement of an earlier theorem again from a more general one. The independence of the curl from the pressure in `ForceCurl` (`NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`, `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate`) follows from `IsForce.spatialCurl_eq` and `IsForce.flatAt_spatialCurl`. Lemma 10.5 of the paper (`NavierStokesR3.Reduction.eq_on_Icc`) follows from `uniqueness_on_Icc`, and the absence of a global solution for the force of a flow of Theorem 1.1 (`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`) from `no_global_solution_of_smoothBlowup`.

The comparator statement (C) of level 7, `NavierStokes.Comparator.navier_stokes_breakdown_R3`, follows from `breakdown_analytic` and `AnalyticBlowup.breakdown_R3`, with the zero datum and a force that is real-analytic in space at the times $0<t<1$ as witnesses. The clause on analyticity of `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` is a case of `not_analyticAt_of_gaps` (`not_analyticAt_of_gaps_of_candidate`).

The module also proves that a slice that is real-analytic on a compact set has analytic bounds there (`analyticBounds_singleton_of_analyticOnNhd`), that a map that is not of Gevrey class one near a point is not real-analytic there (`not_analyticAt_of_not_gevreyAt_one`), and that at a time at which the force of a flow of Theorem 1.1 is real-analytic in space, $\int u_iu_j=(\delta_{ij}/3)\int\lvert u\rvert^2$ (`energy_tensor_of_analyticOnNhd`). All declarations are in the namespace `NavierStokes.AnalyticForce`. Every public theorem of the library depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The library changes no module of the other libraries. The proofs use standard arguments: approximation by Gaussian averages with a partition of unity in time, the comparison argument of the paper, and potentials.

## Navigating the formalization

| File | Contents | Main theorems |
|---|---|---|
| [`Theorem.lean`](Theorem.lean) | Forced blowup with a force that is real-analytic in space before the singular time | `breakdown_analytic`, `AnalyticBlowup`, `breakdown_analytic_core`, `breakdown_companion`, `exists_analyticCompanion`, `analyticCompanion`, `AnalyticCompanion.velocity_eq`, `AnalyticCompanion.no_global_solution`, `AnalyticBlowup.breakdown_R3`, `not_existenceAndSmoothnessRn`, `not_analyticBlowup_of_candidate` |
| [`Companion.lean`](Companion.lean) | The companion of a flow of Theorem 1.1: Gaussian averages with summable correction jets | `exists_admissible`, `decaying_velCorr`, `decaying_preCorr`, `decaying_forceCorr`, `residual_velocity_pressure`, `smoothBlowup_companion` |
| [`Analytic.lean`](Analytic.lean) | The companion fields are real-analytic in space before the singular time | `analyticOnNhd_velocity`, `analyticOnNhd_pressure`, `analyticOnNhd_force`, `SlabField.eventually_temporalDerivative` |
| [`UniformAnalytic.lean`](UniformAnalytic.lean) | Analytic bounds for the companion fields, uniform on compact sets of times inside $(0,1)$ | `analyticBounds_velocity`, `analyticBounds_pressure`, `analyticBounds_force`, `cauchyBounds_mollify`, `gevreyAt_one_of_analyticAt` |
| [`ClayForce.lean`](ClayForce.lean) | The companion force is in the force class of the Clay statement | `forceConditionDecay_companion`, `Decaying.forceConditionDecay`, `forceConditionDecay_add` |
| [`Uniqueness.lean`](Uniqueness.lean) | Whole-space comparison with a bounded reference flow without compact support | `uniqueness_on_Icc` |
| [`NoGlobalSolution.lean`](NoGlobalSolution.lean) | Uniqueness before the singular time and no global solution, without compact support | `velocity_eq_of_smoothBlowup`, `no_global_solution_of_smoothBlowup`, `no_global_solution_of_boundedSmooth_sub` |
| [`CurlReduction.lean`](CurlReduction.lean) | The curl of a force that is analytic at the point $(1,0)$, for every pressure | `spatialCurl_eventuallyEq_zero_of_analyticAt`, `spatialCurl_eq_zero_of_analyticAt`, `not_analyticAt_of_spatialCurl_ne_zero`, `IsForce.spatialCurl_eq`, `flatAt_of_eqOn_of_mem_closure` |
| [`Slice.lean`](Slice.lean) | A force that is real-analytic in space at one time, for every pressure | `IsForce.spatialCurl_eq_zero_of_analyticOnNhd`, `force_eq_zero_of_analyticOnNhd`, `eq_zero_of_analyticOnNhd_of_hasCompactSupport` |
| [`Potential.lean`](Potential.lean) | A potential for a field without curl, and forces that are not analytic in space | `exists_Ioo_not_analyticOnNhd_of_candidate`, `IsForce.exists_Ioo_not_analyticOnNhd`, `exists_spatialCurl_ne_zero`, `IsForce.exists_analyticOnNhd_iff`, `localSingularity_of_analyticAt_of_refined`, `localSingularity_of_analyticAt`, `breakdown_localSingularity_of_analyticAt`, `potential`, `contDiff_potential`, `pressureGradient_potential` |
| [`Gaps.lean`](Gaps.lean) | Schedules with gaps: no force of the velocity is analytic at the point $(1,0)$ | `not_analyticAt_of_gaps`, `exists_flow_not_analyticAt` |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to earlier ones | `not_analyticAt_of_gaps_of_candidate`, `analyticBounds_singleton_of_analyticOnNhd`, `not_analyticAt_of_not_gevreyAt_one` |
| [`Average.lean`](Average.lean) | Averages of the translates of a smooth field | `iteratedFDeriv_average`, `BoundedSmooth.average`, `weighted_norm_iteratedFDeriv_average_sub_le` |
| [`Gaussian.lean`](Gaussian.lean) | The Gaussian average in space | `mollify`, `weighted_mollify_sub_le` |
| [`GaussianAnalytic.lean`](GaussianAnalytic.lean) | Gaussian convolutions of continuous functions with compact support are analytic | `analyticOnNhd_integral_gaussian_translate`, `analyticOnNhd_integral_exp_sub` |
| [`Small.lean`](Small.lean) | Families of fields that are small in every weighted $C^k$ norm, and their series | `Small`, `Decaying`, `SummableJets.decaying_tsum`, `SmallAtEnds` |
| [`TimePartition.lean`](TimePartition.lean) | A smooth partition of unity of the open time interval $(0,1)$ | `hasSum_bump`, `exists_finset_bump`, `exists_Icc_natAbs_le` |
| [`CauchyBounds.lean`](CauchyBounds.lean) | Uniform Cauchy bounds for analytic maps and for families of smooth maps | `exists_norm_iteratedFDeriv_le_of_isCompact`, `CauchyBounds` |

To build this part of the library:

`lake build NavierStokesAnalyticForce`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: a real-analytic force](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#analytic)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-analyticforce)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [ForceCurl](../ForceCurl/README.md), with the lower bound for the curl of the force that the exclusions at the singular point use
