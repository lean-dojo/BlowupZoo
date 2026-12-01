# Level 6: The Euler equations without a force, on the torus

On $\mathbb R^3$ the unforced blowup of this level starts from compactly supported data. This folder has the periodic version. On the torus $\mathbb R^3/\mathbb Z^3$, where the velocity $u$ and the pressure $p$ have period one in each coordinate, the Euler equations without a force are

$$
\partial_t u+(u\cdot\nabla)u+\nabla p=0,\qquad \mathrm{div}\thinspace u=0.
$$

The theorem of Alpöge, Buckmaster and Coiculescu gives a smooth, odd, divergence-free initial velocity and a time $T>0$ with a smooth solution on $[0,T)$ that has no smooth continuation to a longer interval. The vorticity at the origin tends to infinity as $t$ increases to $T$, the time integrals of the suprema of the gradient and of the vorticity are infinite, and the velocity stays bounded. It is an existence statement about one constructed datum.

The proof builds a sequence of smooth approximate solutions, each the one before plus a wave of much higher frequency near the origin that the gradient of the one before amplifies, and passes to the limit. It is analytic: no certified numerical computation and no external program enters it. The Lean proof is the authors' own, included here with their permission.

What sets this theorem apart at level 6 is what it says at the singular time. It names the point where the vorticity blows up, the velocity stays bounded, and away from the lattice the velocity and its time derivative have limits. The other two theorems of the level are OpenAI's blowup without a force on $\mathbb R^3$, in [`Euler/`](../README.md), and the blowup of Alpöge and Buckmaster with a force on $\mathbb R^3$, in [`EulerBlowup/`](../../EulerBlowup/README.md). This library imports neither of them, and the docstring of the library `EulerTorus` in the [lakefile](../../lakefile.lean) lists the modules from outside this folder that it imports. The [page of level 6](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html#comparison) sets the three side by side.

## What we prove

The statement is the authors' own. The proposition [`TorusEuler.FiniteTimeSingularity`](Statement.lean#L208) has no hypotheses. It says that there are an initial velocity $u_0$, a real number $T$, a velocity $u$ and a pressure $p$ with the properties below. Lean does not use a torus: a periodic field is a function on $\mathbb R^3$ that is invariant under every translation by a vector of $\mathbb Z^3$. Every time $t$ below is in $[0,T)$.

- **The datum.** $u_0$ is smooth, periodic, odd and divergence-free, and $u(0)=u_0$.
- **A smooth solution.** $T>0$. The velocity $u$ and the pressure $p$ are smooth as functions of $(t,x)$ on $[0,T)\times\mathbb R^3$, the face $t=0$ included. At each time both are periodic, and $p$ has integral zero over the cube $[-1/2,1/2]^3$. The momentum equation holds at every point, with the time derivative taken within $[0,T)$, so from the right at $t=0$. And $u(t)$ is divergence-free.
- **No continuation.** For no $S>T$ is there a pair $(v,q)$ that is a smooth solution on $[0,S)$ in this sense with $v(t)=u(t)$ for all $t$ in $[0,T)$.
- **Symmetry.** $u(t)$ is odd at every time.
- **The two integrals.** The integrals over $[0,T)$ of the suprema of $\lvert\nabla u(t)\rvert$ and of $\lvert\mathrm{curl}\thinspace u(t)\rvert$ are infinite:

  $$
  \int_0^T\lVert\nabla u(t)\rVert_{L^\infty}\thinspace dt=\infty,\qquad \int_0^T\lVert\mathrm{curl}\thinspace u(t)\rVert_{L^\infty}\thinspace dt=\infty.
  $$

- **Bounded velocity.** There is a constant $C$ such that the supremum of $\lvert u(t)\rvert$ is at most $C$ at every time.
- **Blowup at the origin.** $\lvert\mathrm{curl}\thinspace u(t,0)\rvert$ tends to infinity as $t$ increases to $T$.
- **Limits away from the lattice.** Let $K$ be a compact set in $\mathbb R^3\setminus\mathbb Z^3$ and $m$ a natural number. Then there are an open set $U$ with $K\subseteq U\subseteq\mathbb R^3\setminus\mathbb Z^3$ and a function $g$ of class $C^m$ on $U$ such that every derivative in $x$ of order at most $m$ of $u(t)$ converges to that of $g$, uniformly on $K$, as $t$ increases to $T$. The same holds for the time derivative $\partial_tu(t)$.

In the two integrals and in the bound on the velocity, a supremum is the essential supremum over the cube $[-1/2,1/2]^3$, with values in $[0,\infty]$. For a continuous periodic field it is the supremum. The norm of a matrix is the operator norm.

The library proves the proposition as [`TorusEuler.finiteTimeSingularity`](FiniteTimeSingularity.lean#L103). The statement file [`Statement.lean`](Statement.lean) imports only Mathlib, and its definition [`EulerSingularityWitness`](Statement.lean#L195) collects the properties above for a given datum, time and solution.

The theorem is about one constructed datum. It gives no rate of blowup and no value of $T$, and it says nothing about other data or about $\mathbb R^3$.

**The auxiliary theorem.** An auxiliary note of the authors proves that the construction can be chosen so that the solution extends smoothly through the time $T$ away from the lattice. In Lean this is [`TorusEuler.auxiliaryTerminalSmoothness`](Terminal/AuxiliaryTerminalSmoothness.lean#L136), a proof of the proposition [`TorusEuler.AuxiliaryTerminalSmoothness`](Terminal/AuxiliaryAssembly.lean#L135). Its statement is about the construction, not only about a solution. It says that there are an exponent $b$, a nondecreasing threshold function and a number $N_1$ such that, for every first frequency $N\ge N_1$, a construction with these parameters exists and has three properties:

- For every order $q$ there is an exponent $\psi$ with this property. From some step on, the time derivatives up to order $q$ of an approximate solution are at most the power $\psi$ of its frequency, and those of its residual are at most the power $-5/2$ of the next frequency. This is Lemma 1.3 of the note.
- For all orders $q$ and $m$, from some step on, the time derivative of order $q$ of the change from one approximate solution to the next, without the new wave, has a norm in $C^{m,1/2}$ of at most the inverse of the next frequency. This is Lemma 1.2 of the note.
- There are $T$, $u$ and $p$ such that the times at which the waves are switched on tend to $T$, every approximate solution lives beyond $T$, the properties above hold with $u_0=u(0)$, and $u$ has a smooth extension away from the lattice.

The extension is what the auxiliary theorem adds for the solution ([`HasSmoothOffOriginExtension`](Terminal/SeeleyExtension.lean#L267)): there is a field $g$, defined for all real times, that is smooth on $\mathbb R\times(\mathbb R^3\setminus\mathbb Z^3)$, periodic at each time, and equal to $u$ on $[0,T)\times(\mathbb R^3\setminus\mathbb Z^3)$. Nothing is said about an equation for $g$ at times $t\ge T$.

**The corollaries.** [`Outline.lean`](Outline.lean) proves how the statements fit together. It uses a separate theorem of the library, uniqueness: two solutions in the sense above with the same velocity at time zero have the same velocity on their common interval ([`IsEulerSolution.velocity_eq_on_common_interval`](Limit/PeriodicEulerUniqueness.lean#L123)). The names below are in the namespace `TorusEuler`.

- [`EulerSingularityWitness.eq_of_solution`](Outline.lean#L111): let $u_0$, $T$, $u$ and $p$ be as in the theorem. Then every solution $(v,q)$ on an interval $[0,S)$ with $v(0)=u_0$ has $S\le T$ and $v(t)=u(t)$ for all $t$ in $[0,S)$. So $u$ is the velocity of every solution from this datum, and $T$ is the lifespan of the datum. The statement says nothing about the pressures.
- [`breakdown`](Outline.lean#L140): the statement about the datum alone. There are a smooth, periodic, odd, divergence-free $u_0$ and a time $T>0$ such that a solution from $u_0$ exists on $[0,T)$ and on no interval $[0,S)$ with $S>T$. On $\mathbb R^3$ the statement `Euler.euler_breakdown_R3` of the unforced proof of this level is also about a datum alone, with another conclusion: it excludes a global smooth solution with uniformly bounded energy, and it names no lifespan. The two statements are about different domains and classes of solutions, and no implication between them is proved.
- [`theorem11WithExtension`](Outline.lean#L163): one solution that has the properties of the theorem and the smooth extension of the auxiliary theorem.
- [`finiteTimeSingularity_of_auxiliary`](Outline.lean#L175): the proposition of the auxiliary theorem implies the proposition of the theorem.

## Comparison with the original result

Our starting point is Theorem 1.1 of:

L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Finite-Time Singularity Formation for the Three-Dimensional Euler Equations*, 2026.

The paper, the auxiliary note *Smooth terminal regularity away from the origin* and the Lean proof are in the authors' public repository [EulerBlowupPublic][repo]. The Lean code follows the paper as the authors froze it on 18 November 2026 ([PDF][frozen]). The version submitted to arXiv ([PDF][arxiv]) divides Section 2 differently: it has Lemmas 2.3 to 2.7 and Proposition 2.8 where the frozen version has Lemmas 2.3 to 2.5 and Proposition 2.6. Its title has the words *Three-Dimensional* where the frozen title page has *3-D*. All numbers in this README are those of the frozen version.

The Lean proof is by the authors. It is the package [`formalization/lean`][package] of that repository, included here with the permission of the authors. The authors' repository states no licence for it. A licence notice covers declarations that are adapted from an earlier Lean development, in `ExactAffineEuler`, `Identities`, `LinearFlow`, `LinearFlowExistence`, `MovingFrame` and `Wave` in [`Affine/`](Affine), and in [`Flow/Determinant.lean`](Flow/Determinant.lean), [`Limit/CurlProjection.lean`](Limit/CurlProjection.lean) and [`Phase/Calculus.lean`](Phase/Calculus.lean). The notice is in the header of those files and in [`NOTICE.ccpoint-lean`](NOTICE.ccpoint-lean) in this folder.

The mathematics, the definitions and the statements are the authors'. What changed here is the form of the code:

- **Folders.** The authors' package is one flat folder of modules (a module is one Lean file). Here the modules are in folders by part of the paper, with a few files at the top. Some of the authors' files were split in two, and the header of each file names the file of the authors' repository that it comes from.
- **Modules.** Every file is a module of the Lean module system. Its imports are public, except the imports of general lemmas from outside this folder, which only the proofs of the module see.
- **Statements.** The proofs were adapted to the Lean and Mathlib of this repository. No statement was changed, with seven exceptions, each of which asks for less than the authors' version. Four theorems ask for `Finite` where the authors' versions ask for `Fintype`: `exists_scheduledEulerConstruction_of_uniformPhysicalEstimates` and `finiteTimeSingularity_of_uniformPhysicalEstimates` in [`Induction/ScheduledConstruction.lean`](Induction/ScheduledConstruction.lean), `auxiliaryTerminalSmoothness_of_localTimeStep` in [`Terminal/AuxiliaryAssembly.lean`](Terminal/AuxiliaryAssembly.lean) and `auxiliaryTerminalSmoothness_of_graphStep` in [`Terminal/GraphSchedule.lean`](Terminal/GraphSchedule.lean). Two theorems lost a `Fintype` hypothesis that their proofs do not use: `scheduledPhysicalVelocityBounds` in [`Induction/StageVelocityBounds.lean`](Induction/StageVelocityBounds.lean) and `exists_scheduledPhysicalStage_of_levels` in [`Induction/MeasuredStageReadout.lean`](Induction/MeasuredStageReadout.lean). And the private lemma `norm_multilinear_le_of_coordinate_bounds` in [`Hierarchy/PhaseJetBounds.lean`](Hierarchy/PhaseJetBounds.lean) lost a `DecidableEq` hypothesis of the same kind.
- **Cleanup.** Declarations were deleted when none of these uses them: the two main theorems, the declarations of the authors' ledger of the numbered results (see below), the authors' file `Verify.lean`, which restates selected theorems, and `Outline.lean`. Declarations stated more than once were merged, some of them into lemmas of PDEAtlas, of Mathlib or of [`Core/`](../../Core/README.md). The merges made seven more statements ask for less than the authors' versions: `endpointTorusHasSpatialDerivative_of_hasDerivWithinAt` and its iterate `endpointTorusHasSpatialDerivative_iteratedDerivWithin`, for values in any normed space, in [`Endpoint/JointWordRegularity.lean`](Endpoint/JointWordRegularity.lean); `contDiff_spatialSlice` in [`Flow/TransportedPhase.lean`](Flow/TransportedPhase.lean); and four theorems of [`Terminal/MeanHolderJetBridge.lean`](Terminal/MeanHolderJetBridge.lean) that no longer assume that the space of values is complete: `EndpointSlabHalfHolderJets.eval_lift_terminalTimeJet`, `mul_norm_terminalTimeJet_le_labelNorm`, `mul_norm_terminalTimeJet_le_rawJets` and `slabTimeJet_labelNorm_le_of_wordCap`. The authors' file `TerminalMeanSpatialTimeCommutation.lean` has no module here: the lemma and the iterate that it proved are the two of `Endpoint/JointWordRegularity.lean`.
- **The statement.** [`Statement.lean`](Statement.lean) has the authors' text from the command `open Filter MeasureTheory Set` to the last line `end TorusEuler`, with our name `FiniteTimeSingularity` for their proposition `Theorem11`. This is the whole file after its imports: all definitions and the proposition. Before that command the imports carry the word `public`, and a notice of origin, a description of the file and the line `@[expose] public section` were added.
- **Descriptions.** The descriptions at the head of the files and before many declarations were written or extended here.
- **Added.** [`Outline.lean`](Outline.lean) and [`Constants.lean`](Constants.lean) are not from the authors' repository. They were added here.

Lean follows the route of the paper, with three changes of argument. The paper takes the maximal solution of the datum from the local theory and identifies it with the limit by uniqueness. Lean shows that the limit is smooth before $T$, constructs its pressure, and derives **No continuation** from the blowup of the vorticity at the origin. It uses no local existence theorem. For the vorticity integral the paper quotes the criterion of Beale, Kato and Majda. Lean proves the divergence from the construction: for late waves the interval between two consecutive switching times contributes at least a multiple of a number that tends to infinity. And in the auxiliary theorem the extension is built from a form of Borel's lemma with parameters, where the note uses Seeley's extension theorem. Constants and exponents that the paper leaves unnamed are numbers or parameters in Lean. The [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-torus-euler/viewer/index.html) lists the differences step by step.

What does the statement leave out? **No continuation** excludes a continuation that is a smooth solution in the sense of the statement. It does not speak of weaker solutions. The paper speaks of the maximal classical solution of $u_0$, while Lean does not define the maximal solution of a datum: it exhibits one solution and says that it cannot be continued. Uniqueness is not part of the statement, and the proof does not use it.

The comparator statement [`ComparatorChallenges/EulerTorus.lean`](../../ComparatorChallenges/EulerTorus.lean#L141) is a module, like the files of the library. It has the imports of the authors' `Statement.lean`, each with the word `public`, then the line `@[expose] public section`, then the authors' text with the same one name changed, from the command `open Filter MeasureTheory Set` to the last line `end TorusEuler`. After it come a comment and the theorem with `sorry` in the place of its proof. The comparator builds this file on its own and builds the module `Euler.Torus.FiniteTimeSingularity`. It checks that the module proves `TorusEuler.finiteTimeSingularity` with exactly the statement of the statement file and with no axioms beyond Lean's standard `propext`, `Classical.choice` and `Quot.sound`, and it replays the proof in Lean's kernel. [`ComparatorChallenges/README.md`](../../ComparatorChallenges/README.md) says how to run a challenge. There is no challenge for the auxiliary theorem, whose statement speaks of the construction and so needs the definitions of the library.

## Waves that grow in the shear of the last one

Why should a wave grow at all? A wave of small amplitude can have a large gradient if its wavelength is short, but that alone would give rough initial data, not blowup from smooth data. We need each wave to be almost imperceptible at first, and then to grow in the flow produced by the waves before it.

The first shear needs no amplification. The fluid slides in a fixed direction, with a speed that depends only on the height $x_2$:

$$
U_0(x)=\sin(2\pi x_2)\thinspace(e_1+se_3),\qquad 0<s\le1.
$$

A particle never changes height, so its velocity is constant and the pressure is zero. Over this shear we switch on the first wave, small in velocity and of high frequency near the origin.

Each wave lives in its own frame. A wave with wave vector $k$ and amplitude $a$, with $k\cdot a=0$, has the orthonormal frame $E_1=k/\lvert k\rvert$, $E_2=a/\lvert a\rvert$, $E_3=E_1\times E_2$. Over a background gradient $B$ of trace zero, with entries $B_{ij}=E_i\cdot BE_j$, the frame turns by (2.2):

$$
E_1'=-\nu E_2-B_{13}E_3,\qquad E_2'=\nu E_1-\eta E_3,\qquad E_3'=B_{13}E_1+\eta E_2,\qquad (\log\sigma)'=B_{33}.
$$

Here $\nu=B_{12}$ and $\eta=B_{32}$ are the couplings, and $\sigma=\lvert k\rvert\thinspace\lvert a\rvert$ is the strength of the shear that the wave carries. A wave that has evolved over its background becomes part of the background of the next wave, and the two couplings decide whether and for how long the next wave grows. A strong shear by itself only tilts a vector. In the frame of the wave that carries it, it turns an amplitude along $E_1$ into one along $E_2$, and that gives linear growth. Exponential growth needs a way back, from $E_2$ to $E_1$, and the older gradient supplies it through its coupling $\nu$.

The [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-torus-euler/viewer/index.html) tells the idea in full. It covers the exact waves of Craik and Criminale, the growth of each new wave in the shear of the last one, and the correction with zero displacement of the particle paths at both ends of a time interval, which keeps the pressure Hessian bounded above. It also covers the expansion and the frequency cutoff that make each step.

Each step ends with a frequency cutoff. The next wave needs quantitative control of the derivatives of its parent, and a field with no frequencies above $2\Lambda$ has it: each derivative costs at most a constant times $\Lambda$. So at each step we discard a tail, and the smooth Fourier truncation $S_\Lambda V$ is the next parent. With

$$
\varepsilon=\Lambda^{2-P}\thinspace\bigl(1+\lVert V\rVert_{C_tC^{P,1/2}}\bigr)^2,
$$

where $P$ is the depth of the step, the cutoff changes the velocity in $C_tC^{2,1/2}$ by at most a constant, which depends on $P$, times $\varepsilon$. The new residual and the change of the pressure Hessian are at most a constant times the old residual plus a constant times $\varepsilon$.

The times at which the waves are switched on converge to a finite time $T$, and the limit of the approximate solutions is an Euler solution on $[0,T)$ whose vorticity at the origin tends to infinity. Why does it tend to infinity, and not only become large at each crossing? Two consecutive waves might cancel between crossings. Looking along the wave vector of the newer wave settles this: its own vorticity has no component in that direction, whatever its amplitude, so that component shows the vorticity of its predecessor.

## How the proof is organized

The entry points are [`Statement.lean`](Statement.lean), [`FiniteTimeSingularity.lean`](FiniteTimeSingularity.lean) and [`Outline.lean`](Outline.lean). The folders follow the parts of the paper, one step each:

| Step | Paper | Main results |
|---|---|---|
| **Exact waves** ([`Affine/`](Affine)). The wave equations keep nonzero perpendicular data nonzero and perpendicular, and the frame of a wave moves by equations that contain the couplings $\nu$ and $\eta$ | §2.1, Lemmas 2.1 and 2.2 | [`affineWave_propagation`](Affine/Propagation.lean), [`hasDerivWithinAt_movingFrame`](Affine/MovingFrame.lean) |
| **Amplification** ([`Amplification/`](Amplification)). A comparison with a reference system gives the growing wave, the first time at which the ratio of its couplings has the prescribed value, and bounds from both sides for its strength at that time; then the choice of a later wave | §2.2, Lemmas 2.3 to 2.5, Proposition 2.6; §6.2 | [`ReferenceRiccati.riccati_gain_bound`](Amplification/ReferenceRiccati.lean), [`MovingWaveVector.PhysicalAmplification.exists_growingCrossing`](Amplification/PhysicalAmplificationCrossing.lean), [`MovingWaveVector.exists_frequencySchedule_selectLaterWave`](Amplification/LaterPhysicalAmplification.lean) |
| **The localized wave** ([`Flow/`](Flow), [`Phase/`](Phase)). The flow of a parent in particle labels, the phase that it transports, and bounds for the derivatives of the flow and of the coefficients; calculus in the phase variable, the curl of a potential that keeps a wave divergence-free, and the profile $F$ | §3, Lemma 3.1; §3.1, Proposition 5.1 | [`IsLabelFlowOn`](Flow/TorusLabelFlow.lean), [`transportedProfile_chainRule`](Flow/TransportedPhase.lean), [`exists_parent_coefficientJetBounds`](Flow/ParentCoframeEstimates.lean), [`phasePrimitive`](Phase/Calculus.lean), [`wavePotential`](Phase/WaveCompletion.lean), [`waveProfile`](Phase/WaveProfile.lean) |
| **The problem with two end conditions** ([`Endpoint/`](Endpoint)). The correction with zero displacement at both ends: coercivity, its inverse in the Hölder space $C^{0,1/2}$, and the smooth correction with its pressure for a smooth force, with its derivative bounds | §4, Lemma 4.1, Theorem 4.2; Proposition 5.2; Appendix A, Theorem A.1, Lemma A.2 | [`endpointLabelEnergy_coercive`](Endpoint/Coercivity.lean), [`exists_endpointStrongMixedSolve_uniform`](Endpoint/ConcreteInverses.lean), [`exists_endpointPhysicalForcedMean_withRecovery`](Endpoint/PhysicalMeanSolve.lean) |
| **The expansion** ([`Hierarchy/`](Hierarchy)). The recursion over the levels, its bounds at every order of differentiation, and the approximate solution with its pressure Hessian, its gradient at the origin and its flow | §5.1 to §5.6, the results 5.3 to 5.10; Appendix D, Lemmas D.1 to D.3 | [`FiniteHierarchySolvers.construct`](Hierarchy/FiniteHierarchyConstruction.lean), [`HierarchyTwistedProfile.PhysicalApproximationData`](Hierarchy/PhysicalApproximation.lean), [`hierarchy_level_bounds_withResidualLoss`](Hierarchy/LevelBounds.lean), [`ChildFlow.exists_childFlow_of_scaled_bounds`](Hierarchy/ChildFlow.lean) |
| **The frequency cutoff** ([`Fourier/`](Fourier)). Fourier series on the torus, the cutoff, the Leray projection, and the truncated field, which is the next parent | §5.7, Proposition 5.11; Appendix B, Lemma B.1 | [`smoothFourierCutoff`](Fourier/TorusFourier.lean), [`spatialHolderHalfNorm_cutoffTail`](Fourier/HolderTail.lean), [`exists_truncatedParent_T1`](Fourier/TruncatedParentAdmissibility.lean) |
| **The first wave and the later waves** ([`Launch/`](Launch)). The first wave is launched over the stationary shear, and every later wave in the growing direction over the shear of the wave before it, with its switch, its envelope and its leading pressure | §6, Lemma 6.1; part of Lemma 5.9 | [`stationaryShear`](Launch/StationaryShear.lean), [`firstWaveOrigin_exists`](Launch/FirstWaveInitialization.lean), [`exists_parent_leading_pressure_hessian_bound`](Launch/LaterWavePrimaryPressureBound.lean) |
| **The schedule** ([`Schedule/`](Schedule)). The frequencies, the orders of differentiation that each step controls, the threshold function, and the lengths of the time intervals | Lemma 1.3; Appendix C | [`exists_frequencySchedule_with_fixedOrderCosts`](Schedule/ThresholdSelection.lean), [`activationTimes_converge`](Schedule/ActivationTimes.lean) |
| **The induction** ([`Induction/`](Induction)). The approximate solutions and the waves as records, one step, the whole sequence with bounds that are strong enough to be their own hypothesis, and the main theorem from two estimates | §7, Theorem 7.1 | [`InductiveEulerStage`](Induction/StageConstruction.lean), [`InductiveEulerConstruction`](Induction/StageConstruction.lean), [`exists_scheduledEulerConstruction`](Induction/ScheduledConstruction.lean), [`finiteTimeSingularity_of_laterPrimaryCosts`](Induction/UniformStageEstimates.lean) |
| **The limit** ([`Limit/`](Limit)). The Euler solution and its pressure, the vorticity at the origin, the lifespan, the two integrals, the limits away from the lattice, and uniqueness | §8, Propositions 8.1, 8.2 and 8.4, Corollary 8.3 | [`exists_inductive_periodicEulerSolution`](Limit/PeriodicEulerLimit.lean), [`finiteTimeSingularity_of_inductiveEulerStages`](Limit/InductiveStages.lean), [`IsEulerSolution.velocity_eq_on_common_interval`](Limit/PeriodicEulerUniqueness.lean) |
| **Terminal smoothness** ([`Terminal/`](Terminal)). Bounds for all time derivatives of the approximate solutions, and the extension through the time $T$ | Remark 1.2; the auxiliary note | [`InductiveEulerStages.terminalTimeBounds_of_step`](Terminal/StageTimeBounds.lean), [`exists_smoothExtensionOfClosedTimeSlab`](Terminal/SeeleyExtension.lean), [`auxiliaryTerminalSmoothness`](Terminal/AuxiliaryTerminalSmoothness.lean) |

`finiteTimeSingularity` uses every folder except `Terminal/` and `Paper/`. The auxiliary theorem uses `Terminal/` as well. The folder [`Paper/`](Paper) states the numbered results in the form of the paper and proves them from the folders above.

The authors' ledger [`paper-coverage.md`][ledger] lists, for each of the 35 numbered results of the paper and the 3 of the auxiliary note, the Lean declarations that together establish it. The table gives them with their files in this folder. The names are in the namespace `TorusEuler`. Where the ledger lists more declarations than a row shows, the row says how many more, and the number after a file is the number of the ledger's declarations in it.

| Result | Lean declarations | Files |
| --- | --- | --- |
| Theorem 1.1 | `finiteTimeSingularity`, `IsEulerSolution.velocity_eq_on_common_interval` | [`FiniteTimeSingularity.lean`](FiniteTimeSingularity.lean), [`Limit/PeriodicEulerUniqueness.lean`](Limit/PeriodicEulerUniqueness.lean) |
| Remark 1.2 | `auxiliaryTerminalSmoothness` | [`Terminal/AuxiliaryTerminalSmoothness.lean`](Terminal/AuxiliaryTerminalSmoothness.lean) |
| Lemma 1.3 | `paperLemma13_slowOrders` | [`Paper/ParameterAndLaunchStatements.lean`](Paper/ParameterAndLaunchStatements.lean) |
| Lemma 2.1 | `PaperAffine.exactWave` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Lemma 2.2 | `PaperAffine.movingFrameDerivatives` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Lemma 2.3 | `PaperAffine.additiveComparison` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Lemma 2.4 | `PaperAffine.referenceModel` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Lemma 2.5 | `PaperAffine.finiteComparison` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Proposition 2.6 | `PaperAffine.finiteReturn` | [`Paper/AffineStatements.lean`](Paper/AffineStatements.lean) |
| Lemma 3.1 | `paperLemma31_waveProfile` | [`Paper/ParameterAndLaunchStatements.lean`](Paper/ParameterAndLaunchStatements.lean) |
| Lemma 4.1 | `paper_mean_hardy` | [`Paper/MeanStatements.lean`](Paper/MeanStatements.lean) |
| Theorem 4.2 | `paper_mean_inverse`, `paper_mean_inverse_smooth_force_of_flow`, and 10 more | [`Paper/PhysicalMeanStatements.lean`](Paper/PhysicalMeanStatements.lean) (6), [`Paper/MeanFlowAdapter.lean`](Paper/MeanFlowAdapter.lean) (2), [`Paper/MeanPressureCompatibility.lean`](Paper/MeanPressureCompatibility.lean) (4) |
| Proposition 5.1 | `paperProposition51_parentCoefficients`, `paperProposition51_parentComposition`, and 2 more | [`Paper/ParentCoefficientStatements.lean`](Paper/ParentCoefficientStatements.lean) (3), [`Induction/ParentVelocityEstimates.lean`](Induction/ParentVelocityEstimates.lean) (1) |
| Proposition 5.2 | `paper_mean_columns`, and 2 more | [`Paper/PhysicalMeanStatements.lean`](Paper/PhysicalMeanStatements.lean) (2), [`Paper/MeanFlowAdapter.lean`](Paper/MeanFlowAdapter.lean) (1) |
| Lemma 5.3 | `HierarchyTwistedProfile.exists_paper_hierarchy_inverse`, `LocalizedAmplitude.paper_hierarchy_near_seed`, and 2 more | [`Paper/HierarchyInverse.lean`](Paper/HierarchyInverse.lean) (3), [`Paper/HierarchyActiveInverse.lean`](Paper/HierarchyActiveInverse.lean) (1) |
| Proposition 5.4 | `HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_identity` | [`Paper/HierarchyIdentity.lean`](Paper/HierarchyIdentity.lean) |
| Lemma 5.5 | `HierarchyTwistedProfile.ParentGeometry.paper_hierarchy_relay`, and 2 more | [`Paper/HierarchyRelay.lean`](Paper/HierarchyRelay.lean) (1), [`Paper/HierarchyLeadingEquation.lean`](Paper/HierarchyLeadingEquation.lean) (1), [`Paper/HierarchyUnswitchedRelay.lean`](Paper/HierarchyUnswitchedRelay.lean) (1) |
| Theorem 5.6 | `HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_cutoff`, and 5 more | [`Paper/GenericWaveSwitchDepth.lean`](Paper/GenericWaveSwitchDepth.lean) (1), [`Paper/HierarchyConstruction.lean`](Paper/HierarchyConstruction.lean) (1), [`Paper/HierarchyDepthGeneral.lean`](Paper/HierarchyDepthGeneral.lean) (2), [`Paper/TruncatedHierarchySeed.lean`](Paper/TruncatedHierarchySeed.lean) (1), [`Paper/PhysicalParentInputs.lean`](Paper/PhysicalParentInputs.lean) (1) |
| Lemma 5.7 | `HierarchyTwistedProfile.paperLemma57_graphWeighted`, `paperLemma57_periodicGraphFromCell`, and 5 more | [`Paper/GraphReadout.lean`](Paper/GraphReadout.lean) (5), [`Paper/ParentGraphReadout.lean`](Paper/ParentGraphReadout.lean) (1), [`Paper/PhysicalParentInputs.lean`](Paper/PhysicalParentInputs.lean) (1) |
| Lemma 5.8 | `HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`, `HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_approximateEquation`, and 9 more | [`Paper/PhysicalLaterStep.lean`](Paper/PhysicalLaterStep.lean) (1), [`Paper/ApproximateSolution.lean`](Paper/ApproximateSolution.lean) (2), [`Paper/GenericPhysicalResidual.lean`](Paper/GenericPhysicalResidual.lean) (2), [`Paper/PhysicalParentInputs.lean`](Paper/PhysicalParentInputs.lean) (1), [`Hierarchy/PhysicalVelocityBounds.lean`](Hierarchy/PhysicalVelocityBounds.lean) (4), [`Launch/ActivationPrimaryJetBounds.lean`](Launch/ActivationPrimaryJetBounds.lean) (1) |
| Lemma 5.9 | `HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`, `HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_pressureCenter`, and 6 more | [`Paper/PhysicalLaterStep.lean`](Paper/PhysicalLaterStep.lean) (1), [`Paper/ApproximateSolution.lean`](Paper/ApproximateSolution.lean) (3), [`Paper/GenericPhysicalPressure.lean`](Paper/GenericPhysicalPressure.lean) (2), [`Paper/PhysicalParentInputs.lean`](Paper/PhysicalParentInputs.lean) (1), [`Launch/LaterWavePrimaryPressureBound.lean`](Launch/LaterWavePrimaryPressureBound.lean) (1) |
| Lemma 5.10 | `HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`, `HierarchyTwistedProfile.PhysicalApproximationData.paperLemma510_flowBounds`, and 1 more | [`Paper/PhysicalLaterStep.lean`](Paper/PhysicalLaterStep.lean) (1), [`Paper/FlowBounds.lean`](Paper/FlowBounds.lean) (1), [`Paper/PhysicalParentInputs.lean`](Paper/PhysicalParentInputs.lean) (1) |
| Proposition 5.11 | `paperProposition511_physicalCutoff`, `periodicPoissonPressure_unique` | [`Paper/PhysicalCutoff.lean`](Paper/PhysicalCutoff.lean) |
| Lemma 6.1 | `paperLemma61_firstWave`, `paperLemma61_exists_firstWave` | [`Paper/ParameterAndLaunchStatements.lean`](Paper/ParameterAndLaunchStatements.lean) |
| Theorem 7.1 | `paperTheorem71` | [`Paper/SequenceStatements.lean`](Paper/SequenceStatements.lean) |
| Proposition 8.1 | `InductiveEulerStages.paper_proposition_8_1`, `paper_section_8_of_inductiveEulerStages` | [`Paper/TerminalStatements.lean`](Paper/TerminalStatements.lean) |
| Proposition 8.2 | `paper_section_8_of_inductiveEulerStages` | [`Paper/TerminalStatements.lean`](Paper/TerminalStatements.lean) |
| Corollary 8.3 | `paper_section_8_of_inductiveEulerStages`, `IsEulerSolution.velocity_eq_on_common_interval` | [`Paper/TerminalStatements.lean`](Paper/TerminalStatements.lean), [`Limit/PeriodicEulerUniqueness.lean`](Limit/PeriodicEulerUniqueness.lean) |
| Proposition 8.4 | `paper_section_8_of_inductiveEulerStages` | [`Paper/TerminalStatements.lean`](Paper/TerminalStatements.lean) |
| Theorem A.1 | `paperTheoremA1`, and 4 more | [`Paper/AppendixAInverse.lean`](Paper/AppendixAInverse.lean) (3), [`Paper/AppendixARecovery.lean`](Paper/AppendixARecovery.lean) (2) |
| Lemma A.2 | `paperLemmaA2_spatial_holder`, `paperLemmaA2_mixed_holder`, and 12 more | [`Paper/AppendixAFreezingHolder.lean`](Paper/AppendixAFreezingHolder.lean) (7), [`Paper/AppendixAFreezingBounded.lean`](Paper/AppendixAFreezingBounded.lean) (4), [`Paper/AppendixAFreezingWordBounds.lean`](Paper/AppendixAFreezingWordBounds.lean) (1), [`Endpoint/ConcreteSpatialBootstrap.lean`](Endpoint/ConcreteSpatialBootstrap.lean) (2) |
| Lemma B.1 | `paperLemmaB1_bernstein`, `paperLemmaB1_cutoff_tail`, and 18 more | [`Paper/AppendixB.lean`](Paper/AppendixB.lean) (10), [`Paper/AppendixBLInfinity.lean`](Paper/AppendixBLInfinity.lean) (2), [`Paper/AppendixBBernsteinReal.lean`](Paper/AppendixBBernsteinReal.lean) (1), [`Paper/AppendixBLInfinityReal.lean`](Paper/AppendixBLInfinityReal.lean) (4), [`Fourier/TruncatedParentProjectedMomentum.lean`](Fourier/TruncatedParentProjectedMomentum.lean) (1), [`Fourier/TruncationFourierCommutation.lean`](Fourier/TruncationFourierCommutation.lean) (1), [`Fourier/PhysicalCutoffEstimates.lean`](Fourier/PhysicalCutoffEstimates.lean) (1) |
| Lemma D.1 | `paperLemmaD1_product`, and 4 more | [`Paper/AppendixDFields.lean`](Paper/AppendixDFields.lean) (5) |
| Lemma D.2 | `paperLemmaD2_mul`, `paperLemmaD2_inverse`, and 5 more | [`Paper/AppendixD.lean`](Paper/AppendixD.lean) (3), [`Paper/AppendixDMultiIndex.lean`](Paper/AppendixDMultiIndex.lean) (4) |
| Lemma D.3 | `paperLemmaD3_lifting`, and 3 more | [`Paper/AppendixDLifting.lean`](Paper/AppendixDLifting.lean) (4) |
| Note, Theorem 1.1 | `auxiliaryTerminalSmoothness` | [`Terminal/AuxiliaryTerminalSmoothness.lean`](Terminal/AuxiliaryTerminalSmoothness.lean) |
| Note, Lemma 1.2 | `auxiliaryLemma12`, and 2 more | [`Paper/AuxiliaryStatements.lean`](Paper/AuxiliaryStatements.lean) (1), [`Terminal/AuxiliaryTerminalSmoothness.lean`](Terminal/AuxiliaryTerminalSmoothness.lean) (1), [`Terminal/ScheduledNormContinuity.lean`](Terminal/ScheduledNormContinuity.lean) (1) |
| Note, Lemma 1.3 | `auxiliaryLemma13`, and 3 more | [`Paper/AuxiliaryStatements.lean`](Paper/AuxiliaryStatements.lean) (2), [`Terminal/AuxiliaryTerminalSmoothness.lean`](Terminal/AuxiliaryTerminalSmoothness.lean) (1), [`Terminal/ScheduledNormContinuity.lean`](Terminal/ScheduledNormContinuity.lean) (1) |

## Understanding the constants

The construction fixes its numbers before the first wave is added. Among them are the factor by which the gains grow from one wave to the next, the ratios of the couplings at which the waves are switched on, the lengths of the time intervals and the gain of the reference solution. Later steps use each of them, and the proof of a number often shows more than its statement keeps. Which values does Lean prove, which follow from which, and how much room do the later steps have?

In [`Constants.lean`](Constants.lean) we register these numbers in our [web of constants](../../Constants/README.md), with the theorems that link them, and the `propagate_constants` command proves the values that follow. The main chain runs through the couplings. The gains $L_j=4\log\lambda_{j+1}$ grow by a factor of at least 640 from one wave to the next, so the ratios $\varepsilon=L^{-2}$ prescribed at successive crossings fall by a factor $\rho$ of at most $1/640^2$. A crossing changes the logarithm of the first coupling by at most twice the ratio, so

$$
\Bigl\lvert\log\frac{\nu_j}{2\pi}\Bigr\rvert\le\frac{2\thinspace\varepsilon_1}{1-\rho}.
$$

The floor (1.13) makes $\log\lambda_0\ge4\cdot960^3$, so the first ratio $\varepsilon_1$ is tiny, and the first couplings stay within the factor $e^{\pm c\thinspace\varepsilon_1}$ of $2\pi$, where $c$ is the drift.

| Number | The authors' theorems | Derived by propagation |
|---|---|---|
| The ratio step $\rho$ between successive crossings | at most $1/32$ | at most $1/409600$ |
| The drift $c$ | $4$ | $819200/409599$ |
| The first ratio $\varepsilon_1$ | not stated | at most $2.97449156\times10^{-32}$ |
| The first couplings $\nu_j$ | between $\pi$ and $4\pi$ | between $6.2831853$ and $6.28318531$ |

The conditions that the later steps ask for close with room to spare. Proposition 2.6 needs $0<\varepsilon_+\le\varepsilon/32$, with margin $1/32-1/409600$. The choice of a later wave needs $\pi\le\nu\le4\pi$, which holds when $c\thinspace\varepsilon_1\le\log2$, with margin $\log2$ up to $6\times10^{-32}$. Above a common first frequency the half lengths $\tau_j$ of the time intervals shrink by a factor of at most $1/4$ from one wave to the next, so every tail $\sum_{n\ge0}\tau_{j+n}$ is at most $4/3$ times $\tau_j$. A factor below 2 keeps the limit of the activation times below every endpoint $S_j=t_j+2\tau_j$, so this condition holds with margin $2/3$.

Some of the room is not used. The proof of `riccati_gain_bound` shows the deficit $1/4$, and the proof of Lemma 2.4 in the paper shows $(\log2)/4$, but the statement keeps 1. So the exponent of the early bound (2.15) stays 3, where the deficit $1/4$ would give $9/4$.

## Navigating the formalization

Start with [`Statement.lean`](Statement.lean) and [`Outline.lean`](Outline.lean). Besides the step folders, this folder holds:

| Folder or file | Contents | Paper | Entry points |
|---|---|---|---|
| [`Statement.lean`](Statement.lean) | The definitions of the statement, and the proposition | Theorem 1.1 | `IsEulerSolution`, `EulerSingularityWitness`, `FiniteTimeSingularity` |
| [`FiniteTimeSingularity.lean`](FiniteTimeSingularity.lean) | The main theorem | Theorem 1.1 | `finiteTimeSingularity` |
| [`Outline.lean`](Outline.lean) | The corollaries: the statement about the datum, and the theorem with the extension | | `breakdown`, `theorem11WithExtension` |
| [`Constants.lean`](Constants.lean) | The numbers of the proof in the web of constants: the growth of the gains, the ratios of the couplings, the first couplings, the half lengths of the time intervals and the early bound, with the theorems that link them | Lemma 2.4, (2.15), (7.3), (7.7), (7.9) | `Constants.ratioStep_le_of_gainRatio`, `Constants.drift_le_of_ratioStep`, `Constants.couplingUpper_le_of_drift` |
| [`Paper/`](Paper) | The numbered results in the form of the paper, proved from the folders above | every numbered result | the table of numbered results |
| [`NOTICE.ccpoint-lean`](NOTICE.ccpoint-lean) | The licence notice of the adapted declarations | | |

No module outside `Paper/` imports a module of `Paper/`. Some modules of the step folders serve only `Paper/` or `Outline.lean`: [`Affine/ExactAffineEuler.lean`](Affine/ExactAffineEuler.lean) (the Euler equations for the exact wave on $\mathbb R^3$), [`Limit/PeriodicEulerUniqueness.lean`](Limit/PeriodicEulerUniqueness.lean) with [`Limit/PeriodicEnergyCancellation.lean`](Limit/PeriodicEnergyCancellation.lean) (uniqueness), and [`Terminal/ScheduledNormContinuity.lean`](Terminal/ScheduledNormContinuity.lean) (continuity in time of the norms in the two lemmas of the note). [`Hierarchy/TransversePressure.lean`](Hierarchy/TransversePressure.lean), which holds the identity (5.16) for the pressure of the transverse equation, is imported by no module.

To build this part of the library:

`lake build EulerTorus`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-torus-euler/viewer/index.html): the whole proof for mathematicians, step by step, with the Lean statements of the main results compared clause by clause in an appendix
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.pdf)
- [Level 6 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html)
- [The entry of the zoo](https://lean-dojo.github.io/BlowupZoo/zoo/euler-unforced-torus.html)
- The paper in the authors' repository: [the version of 18 November 2026][frozen], which the Lean code follows, [the version submitted to arXiv][arxiv], and the auxiliary note, `terminal_smoothness.pdf` in [`frozen-manuscript/auxiliary`][note]
- Previous level: the forced Boussinesq system, [for every buoyancy constant](../../BoussinesqBlowup/README.md) and [from an explicit datum](../../AffineCore/README.md)
- The other theorems of level 6: [unforced Euler in the whole space](../README.md) and [forced Euler](../../EulerBlowup/README.md)
- Next level: [the Boussinesq equations in the half-plane](../../BoussinesqBlowup/Boundary/README.md) and [the axisymmetric Euler equations in a cylinder](../../EulerBlowup/Boundary/README.md)

[repo]: https://github.com/mcoiculescu/EulerBlowupPublic
[package]: https://github.com/mcoiculescu/EulerBlowupPublic/tree/36d39611/formalization/lean
[frozen]: https://github.com/mcoiculescu/EulerBlowupPublic/blob/36d39611/frozen-manuscript/paper.pdf
[arxiv]: https://github.com/mcoiculescu/EulerBlowupPublic/blob/36d39611/manuscript/paper.pdf
[note]: https://github.com/mcoiculescu/EulerBlowupPublic/tree/36d39611/frozen-manuscript/auxiliary
[ledger]: https://github.com/mcoiculescu/EulerBlowupPublic/blob/36d39611/formalization/paper-coverage.md
