# Level 7: The forced Navier–Stokes equations

The fluids of [level 6](../Euler/README.md) and level 6.5 have no viscosity. Level 7 adds viscosity and allows a force. With viscosity $\nu>0$ and a force $f$, the Navier–Stokes equations on $\mathbb{R}^3$ are

$$
\partial_t u+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,\qquad\mathrm{div}\thinspace u=0.
$$

The blowup of this level is a construction, due to OpenAI. For every $\nu>0$ it builds a flow that starts at rest and solves these equations on $[0,1)$ with a smooth force of compact support. Its speed is unbounded as $t$ approaches $1$. A collapsing vortex core carries the blowup, and amplified oscillations supply the force that the core alone would need. So some smooth datum and some smooth force have no global smooth solution: on $\mathbb{R}^3$ none of bounded energy, and on the torus $\mathbb{R}^3/\mathbb{Z}^3$ none that is periodic. The theorems don't say that a given force leads to blowup, and they say nothing about the equations without a force.

The two Lean theorems are worded after alternatives (C) and (D) of the Clay Institute's description of the Navier–Stokes problem, which allow a force. We've also used this level as the starting point for eleven further libraries in this folder. Each of them asks what happens to the blowup when one thing is changed, and none of them removes the force.

## What we prove

A global smooth solution with viscosity $\nu$, initial velocity $u_0$ and force $f$ is a pair $(v,p)$ that is $C^\infty$ on $\mathbb{R}^3\times[0,\infty)$ with

$$
\partial_t v+(v\cdot\nabla)v=\nu\Delta v-\nabla p+f,\qquad\mathrm{div}\thinspace v=0,\qquad v(\cdot,0)=u_0.
$$

The time derivative at $t=0$ is taken from the right.

The first comparator statement, [`navier_stokes_breakdown_R3`](../ComparatorChallenges/NavierStokes.lean#L273), is alternative (C). For every $\nu>0$ there are an initial velocity $u_0$ on $\mathbb{R}^3$ and a force $f$ on $\mathbb{R}^3\times[0,\infty)$ with the following properties:

- **A smooth, rapidly decaying datum.** $u_0$ is smooth and divergence-free, and every derivative of $u_0$ decays faster than any power of $1+\lvert x\rvert$.
- **A smooth, rapidly decaying force.** $f$ is smooth, and every derivative of $f$ decays faster than any power of $1+\lvert x\rvert+t$.
- **No global solution of bounded energy.** There is no global smooth solution $(v,p)$ for which $v(\cdot,t)$ is square-integrable at every time $t\ge0$ and the energy $\int\lvert v(x,t)\rvert^2\thinspace dx$ is bounded uniformly in $t$.

The second, [`navier_stokes_breakdown_periodic`](../ComparatorChallenges/NavierStokes.lean#L280), is alternative (D) on the torus. For every $\nu>0$ there are $u_0$ and $f$, both of period $1$ in each coordinate of space, such that:

- **A smooth periodic datum.** $u_0$ is smooth and divergence-free.
- **A smooth periodic force.** $f$ is smooth, and every derivative of $f$ decays faster than any power of $1+t$.
- **No global periodic solution.** There is no global smooth solution $(v,p)$ with $v$ and $p$ of period $1$ in each coordinate of space.

The library proves them as [`NavierStokes.Comparator.navier_stokes_breakdown_R3`](Comparator/Solution.lean#L45) and [`NavierStokes.Comparator.navier_stokes_breakdown_periodic`](Comparator/Solution.lean#L58), for every $\nu>0$. In both proofs the initial velocity is zero, and the force is the one that the construction produces. The statement file [`ComparatorChallenges/NavierStokes.lean`](../ComparatorChallenges/NavierStokes.lean) imports only Mathlib and defines every notion of the two statements.

Theorems (C) and (D) only say that some datum and force have no global smooth solution. The library also proves the two results of the paper that they come from, in the form of the paper. [`NavierStokesR3.breakdown`](R3/Theorem.lean#L52) gives, for every $\nu>0$, a velocity $u$, a pressure $p$, a force $f$ and a compact set $K$ such that:

- **A smooth flow from rest.** $u$ and $p$ are $C^\infty$ on $[0,1)\times\mathbb{R}^3$, $u(0,\cdot)=0$, $\mathrm{div}\thinspace u=0$, and the equations hold with the force $f$ for $0<t<1$.
- **A force of compact support.** $f$ is smooth on all of space-time, and its support is compact and lies in $t>0$.
- **One compact set.** For $0\le t<1$ the supports of $u(t,\cdot)$ and $p(t,\cdot)$ lie in $K$.
- **Bounded energy.** The kinetic energy $\frac12\int\lvert u(t,x)\rvert^2\thinspace dx$ is bounded uniformly for $0\le t<1$.
- **Blowup at time one.** The speed $\lvert u(t,x)\rvert$ is unbounded as $t$ increases to $1$.
- **No global solution.** No global smooth solution with the same force and zero initial velocity has uniformly bounded kinetic energy.

[`NavierStokes.PeriodicPaper.periodic_corollary`](Periodic/Paper/Theorem.lean#L307) is the corresponding result on the torus, Corollary 10.6 of the paper. Its proof compresses the whole-space flow, with the singular time kept at one, and sums its integer translates.

A few more theorems come with the proof. `breakdown` is derived from [`NavierStokesR3.breakdown_with_initial_rest`](Outline.lean#L276), which adds that the flow is at rest for $\lvert t\rvert\le3/8$. `NavierStokesR3.breakdown_with_dissipation` adds the energy and dissipation bounds of Lemma 10.4. `NavierStokesR3.H3Comparison.breakdown_with_maximalH3` shows that the flow is a maximal strong $H^3$ solution with lifespan exactly one. Theorem 3.1 of the paper, the local theorem, is [`NavierStokes.LocalPaper.local_theorem`](Local.lean#L288), and the proofs of (C) and (D) do not use it.

## Comparison with the original result

Our starting point is Theorem 1.1 and Corollary 10.6 of:

OpenAI, *Finite time blowup for Navier–Stokes*, 2026. [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).

Theorem 1.1 (page 1) says that for every $\nu>0$ there are a smooth force $f$ with compact support in $\mathbb{R}^3\times(0,\infty)$, a compact set $K$, and smooth $u$, $p$ on $\mathbb{R}^3\times[0,1)$ that solve the equations from zero velocity. Their supports lie in $K$, the energy is bounded on $[0,1)$, and $\limsup\lVert u(t)\rVert_{\infty}=\infty$ as $t$ increases to $1$. Consequently no smooth solution on $\mathbb{R}^3\times[0,\infty)$ with the same force and datum has bounded kinetic energy. Corollary 10.6 (page 125) is the corresponding statement on the torus.

The comparator statements come from C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, the description of the problem by the Clay Mathematics Institute ([PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)). Its alternatives (C) and (D), on page 2, allow a force. The periodicity of the pressure in (D) follows the errata on page 6 of the description. Our statement file adapts the formalization of that description in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures). What this repository checks is that Lean's kernel, the small program that checks every proof, accepts the proofs of these two statements. Whether they settle the prize problem is for the Clay Institute to judge.

The Lean proof comes from OpenAI's repository [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler). It was moved here onto [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) and [SymLean](https://github.com/lean-dojo/SymLean). The record of that project, [`NavierStokesAndEuler.yaml`](../ComparatorChallenges/NavierStokesAndEuler.yaml), gives its review status as self-assessed.

So what exactly do (C) and (D) capture? Only the exclusion of a global smooth solution, for some datum and force. They do not state the zero datum, the compact support of the force, or the solution on $[0,1)$ and its blowup. The two library theorems state those. The paper bridges the two with two sentences after Theorem 1.1, and with remarks in the proofs that the force has the required decay and that the pressure is periodic. The translation between the definitions is not written out there. In Lean the bridge is two theorems, which prove the conditions on the datum, the force and the class of solutions from the records of the library.

There are a few more subtleties of form. The Clay statement bounds every partial derivative of the datum and the force, while Lean bounds the norm of the full $m$-th derivative. Both conditions hold for the same data, but this equivalence is an argument on paper and isn't proved in Lean. In the library theorems the force is extended by zero to all of space-time, the equations are imposed for $0<t<1$, and the $L^\infty$ norm is written with points. On the torus the fields are periodic fields on $\mathbb{R}^3$. Where Corollary 10.6 speaks of *the* solution, Lean gives a solution, and its uniqueness is a separate theorem, `NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc`.

The Lean proof follows the paper step by step, but at some places it argues in another way. For instance, the paper fixes $0<h<1/100$, and Lean takes $h\le1/1000$. The paper reads the blowup off the growth of the swirl along a ray, while Lean reads it off the axial velocity at the origin, which is exactly $j(1-t)^{-(1/2+h)}$ for the base flow. In Lemma 6.1 the paper takes some coloring of a graph of bounded degree, and Lean an explicit one, with 2250 colours. We list [every place where the Lean route differs from the paper](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#routes) in the notes of the proof graph. Two steps are proved in two ways, and we keep the replaced proofs in [`Original/`](Original/README.md).

## From a residual to a smooth force

The starting point is almost a tautology. If we define the force as the residual

$$
f=\partial_t u+(u\cdot\nabla)u-\nu\Delta u+\nabla p,
$$

then any divergence-free velocity $u$ with a pressure $p$ solves the forced equations. So we need a velocity that becomes unbounded as $t$ increases to $1$ while its residual extends smoothly through $t=1$. We can build the flow for $\nu=1$ and rescale it to any $\nu$ by (10.22),

$$
u_\nu(x,t)=\sqrt{\nu}\thinspace u\left(\frac{x}{\sqrt{\nu}},t\right),\qquad p_\nu=\nu\thinspace p,\qquad f_\nu=\sqrt{\nu}\thinspace f,
$$

with the same change of the space variable in $p_\nu$ and $f_\nu$. Only space changes, so the initial time, the singular time one and the positive-time support of the force are kept.

The leading field is an axisymmetric vortex core that contracts self-similarly towards the origin. Write $\tau=1-t$ and fix a small exponent $h>0$. The radial width of the core is of order $\tau^{1/2}$ and its axial length of order $\tau^{1/2-h}$. Its azimuthal and axial speeds are of order $\tau^{-1/2-h}$, while its kinetic energy, of order $\tau^{1/2-3h}$, tends to zero. In its central part the fluid spirals inward and flows axially on opposite sides of a layer close to $z=0$.

The core solves its leading momentum equations, and so does the purely azimuthal heat flow outside it. Joining the two leaves a residual in the annulus between them, the negative divergence of a stress supported there. This residual becomes unbounded as $t$ increases to $1$. It is the force that the vortex alone would need, and it is not smooth.

So where can the missing stress come from? From the fluid itself. Oscillatory pulses, each seeded by an exponentially small force and amplified by the shear of the vortex, produce it through the averaged quadratic products of two families of waves. This works only if the stress lies in an open cone, the admissible cone of Lemma 4.5, and Theorem 4.6 chooses the profiles of the vortex so that it does. Daneri and Székelyhidi used oscillations to realize a prescribed stress in their Euler constructions, and Córdoba and Martínez-Zoroa built singularities of the forced Euler equations by successive amplification of increasingly concentrated vortex layers. Here the amplified pulses supply the missing force on a collapsing vortex.

Three things have to be paid for. Pulses with distinct labels whose supports overlap are separated in an auxiliary torus variable, so that their products vanish. Compactly supported corrections of the mean flow remove the angular average of the residual and its radial moment defects. And the corrections come in cycles. Each cycle raises the decay exponent of the residual by $1/10$, and the corrections, summed with shrinking cutoffs, give a local field whose residual vanishes to every order at the singular point, the origin at $t=1$.

Every correction vanishes near the axis. So for $t$ close to $1$ the velocity at the origin is that of the base flow,

$$
u(t,0)=j\thinspace(1-t)^{-(1/2+h)}e_z,
$$

with a constant $j>0$, and the speed there is unbounded.

The field is then cut off in space and time. Its residual is extended to a smooth force with compact support in positive time, and its energy and dissipation are bounded. The last step is Lemma 10.5: a smooth solution of bounded energy with the same force and zero datum agrees with the constructed velocity on every $[0,T]$ with $T<1$. A global one would be bounded near the singular point, where the constructed speed is unbounded, so there is none.

The [notes of the proof graph](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#idea) and the [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-openai-navier-stokes/viewer/index.html) tell the rest of the idea, including the cycles of corrections and the loop of shears behind the cone.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). It proves Theorem 1.1 as [`breakdown_with_initial_rest`](Outline.lean#L276) in four steps: the flow at viscosity one, the rescaling to viscosity $\nu$, the exclusion of a global solution, and the fact that the flow is at rest for small times.

The table follows the construction in the order of the paper. Its first seven steps build the flow at viscosity one. The eighth is the rescaling and the exclusion, and the ninth is the corollary on the torus, proved in [`Periodic/`](Periodic).

| Step | What it gives | Main result |
|---|---|---|
| The leading profile (§4, Theorem 4.6) | A profile whose stress lies in the admissible cone on the whole annulus | [`nonempty_profileData`](Profiles.lean#L264) |
| The base flow (§5, Proposition 5.5) | The profile corrected to every order. Its residual is the stress force plus an error that vanishes to every order at the singular point, and its speed at the origin tends to infinity | [`residual_identity`](Base.lean#L479), [`error_jetRate`](Base.lean#L487), [`axis_tendsto`](Base.lean#L519) |
| Separation (§6, Lemma 6.1) | Pulses with overlapping supports get disjoint supports in an auxiliary torus variable, so that their products vanish | [`exists_slotSystem`](Waves.lean#L461) |
| Oscillations (§7, Proposition 7.5) | For each label, the averaged products of the two waves of a pair produce a prescribed stress in the cone of the pair, a step of the proof of the proposition | [`diagonal_pair_reconstruct`](Waves.lean#L812) |
| Mean corrections (§8, Lemma 8.7) | Compactly supported corrections remove the angular average of the residual; five moment equations are solved for them | [`five_rows`](Mean.lean#L371) |
| The cycle and the local field (§9, Propositions 9.6 and 9.9) | Each correction cycle raises the decay exponent of the residual by $1/10$, and the sum of the corrections has unbounded speed at the origin | [`state_runInvariant`](Actual.lean#L580), [`origin_blowup`](Iteration.lean#L317) |
| Compact forcing (§10.1 to §10.3) | The fields are localized and the residual is extended to a force with compact support in positive time, with a uniform bound on the energy | [`of_localized_fields`](R3.lean#L185) |
| Rescaling and breakdown (§10.4, Lemma 10.5) | The flow is rescaled to viscosity $\nu$, and a global solution of bounded energy is excluded | [`candidate_at_viscosity`](R3/Scaling/Viscosity.lean#L278), [`no_global_solution_one`](R3/Candidate/Breakdown.lean#L46) |
| The torus (§10.5, Corollary 10.6) | The compactly supported construction is made periodic | [`periodic_corollary`](Periodic/Paper/Theorem.lean#L307) |

Two steps are proved in two ways. The loop of Lemma C.1 is built from the Poisson kernel instead of an exponential tilt whose variance is solved for. The charts of a correction state are compared in three of its fields instead of all seven. The proofs they replaced are the library `NavierStokesOriginal` in [`Original/`](Original/README.md).

## Certified computation

The proof is analytic. Some elementary bounds, most of them in [`Profiles/`](Profiles), are proved with the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean) (a tactic is a command that builds a proof). The level also uses the certified constants of [`Core/Numerics/CertifiedBounds.lean`](../Core/Numerics/CertifiedBounds.lean):

| Constant | Certified bound | Tactic |
|---|---|---|
| The pulse energy debt, `pulse_energy_debt_lower` | $(1-e^{-26})/4>2499999999987\cdot10^{-13}$, within $1.3\cdot10^{-12}$ of its upper limit $1/4$ | `cega` |
| A pulse integral, `pulse_integral_lower` | integrating the exact pulse ramp over $[1/50,10]$ gives the lower bound $0.24504923279$ | `cega` |
| A pulse integral, `pulse_integral_upper` | treating the initial ramp apart from its affine continuation gives $1/4-(103/20000)e^{-1/25}<0.24505193439$ | `cega` |
| The exterior heat radius factor, `exterior_exp_upper` | $e^{1/5}<1.22140275817$ | `cega` |
| The chart logarithm ratio, `chart_log_ratio_mem_Ioo` | $\log(4-\sqrt2)/\log(4+\sqrt2)$ lies in $(0.562471372415,0.562471372417)$ | FloatLib's `interval`, with Taylor degree 32 for the twelve digits |

The routine calculations use SymLean's `cas` tactic. It proves derivatives and integrals of explicit expressions, such as `NavierStokes.FlatKernelBounds.hasDerivAt_coordinate`, `NavierStokes.TailEnergyBounds.integral_shift_exp` and the exact pulse energy integral `NavierStokes.RadialSchedule.pulse_negative_energy_integral`.

## Navigating the formalization

Start with [`Outline.lean`](Outline.lean). Each step folder has a file of the same name that states the main result of the step and describes its subfolders. Where the texts at the head of these files say LeanPDE, they mean PDEAtlas, by the name of its Lake package. Shared lemmas of this proof and of the Euler proof are in [`Core/`](../Core/README.md).

| Folder or file | Contents | Paper |
|---|---|---|
| [`Outline.lean`](Outline.lean), [`ProblemStatement.lean`](ProblemStatement.lean) | The steps and Theorem 1.1; the properties of a flow that blows up at time one | §3 |
| [`Profiles.lean`](Profiles.lean), [`Profiles/`](Profiles) | The leading profile and its stress in the admissible cone | §4, Appendices A to C |
| [`Base.lean`](Base.lean), [`Base/`](Base) | The base flow, corrected to every order | §5 |
| [`Torus.lean`](Torus.lean), [`Torus/`](Torus) | Charts, cutoffs and the auxiliary torus that separates the pulses | §6 |
| [`Waves.lean`](Waves.lean), [`Waves/`](Waves) | Phases, the pulse equation and the waves that produce the stress | §7 |
| [`Mean.lean`](Mean.lean), [`Mean/`](Mean) | Mean corrections, the pressure and the moment equations | §8 |
| [`Iteration.lean`](Iteration.lean), [`Iteration/`](Iteration) | The correction cycle in general form and the assembly of the local field | §9 |
| [`Actual.lean`](Actual.lean), [`Actual/`](Actual) | The cycle run with the chosen parameters, and the chosen local field | §9.3 |
| [`Local.lean`](Local.lean), [`Local/`](Local) | The local theorem, Theorem 3.1; the proofs of (C) and (D) do not use it | §3 |
| [`R3.lean`](R3.lean), [`R3/`](R3) | Localization, the force, the energy, the exclusion of a global solution, the rescaling in $\nu$ | §10.1 to §10.4 |
| [`Periodic/`](Periodic) | The construction on the torus | §10.5 |
| [`Analysis/`](Analysis) | General tools: smooth extensions, parameter dependence, periodic integration, Volterra estimates | |
| [`Comparator/`](Comparator) | The definitions of the statement file and the proofs of (C) and (D) | |

The folder also holds libraries of their own, each with its own README: the two replaced steps, eleven libraries of further theorems about the blowup of this level, and levels 8 and 9.

| Folder | Contents |
|---|---|
| [`Original/`](Original/README.md) | The two replaced steps |
| [`Robustness/`](Robustness/README.md) | The constructed flow in more detail, the force of the base flow and of the stages from below, perturbed fields |
| [`Quantitative/`](Quantitative/README.md) | Statements in the parameters of the construction: schedules with gaps, lower bounds for the force in the bands of scales, finitely many cycles |
| [`Relax/`](Relax/README.md) | What separates the theorem from the unforced problem, and blowup theorems with one hypothesis changed |
| [`LeiRen/`](LeiRen/README.md) | Statements of Lei and Ren (arXiv:2609.35406, arXiv:2611.06869) for the objects of the library: explicit constants, the cone of the complete stress and shear on a full true cone, the speed read in the heat exterior, the base expansion cut after a finite order |
| [`Regularity/`](Regularity/README.md) | A priori estimates for the forced equations, and lower bounds for the force of every flow with the properties of Theorem 1.1 |
| [`ForceCurl/`](ForceCurl/README.md) | The curl of the force from below, for every pressure, for cutoff scales that are spaced apart |
| [`Hypo/`](Hypo/README.md) | The unforced Euler blowup of level 6 against a dissipation: scale comparisons, comparison estimates for an abstract dissipation, the damped case; no blowup theorem for a dissipation of positive order |
| [`Experiments/`](Experiments/README.md) | The thought experiments of the proof graph, checked: theorems and certified numbers for the effect of changing one thing |
| [`AnalyticForce/`](AnalyticForce/README.md) | A modified forced blowup whose force is real-analytic in space before the blowup time, without compact support, and what analyticity of a force excludes |
| [`Precision/`](Precision/README.md) | The size of the waves against the vortex with constants that are not computed, rounding for every radix and precision, underflow, aliasing, the time at which the motion starts |
| [`SelfSimilar/`](SelfSimilar/README.md) | Which self-similar forms the constructed velocity can have: none exactly on a cylinder at the blowup point, one as a limit away from the waves |
| [`Nonuniqueness.lean`](Nonuniqueness.lean), [`Nonuniqueness/`](Nonuniqueness/README.md) | Level 8 |
| [`Unforced/`](Unforced/README.md) | Level 9: the Lean package of Alpöge and Buckmaster for the equations without a force, whose theorems are implications from a certificate that is not released |

To build this part of the library:

`lake build NavierStokes`

The replaced steps are the library `NavierStokesOriginal`, which is not part of plain `lake build`. The further theorems are the eleven libraries from `NavierStokesRobustness` to `NavierStokesSelfSimilar`.

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-openai-navier-stokes/viewer/index.html): the whole proof for mathematicians, step by step
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf): the Lean statements set against Theorem 1.1, Corollary 10.6 and the alternatives (C) and (D), clause by clause
- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [The proof graph, with its notes](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html)
- [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html): the questions that the further libraries answer
- [Previous level: the Boussinesq equations with a boundary](../BoussinesqBlowup/Boundary/README.md) and [the axisymmetric Euler equations in a cylinder](../EulerBlowup/Boundary/README.md)
- [Next level: nonuniqueness of Leray–Hopf solutions](Nonuniqueness/README.md)
