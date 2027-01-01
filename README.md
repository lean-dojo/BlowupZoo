<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/readme-heading-dark.png">
    <img src=".github/assets/readme-heading.png" alt="BlowupZoo: Singularity Formation in Differential Equations" width="900">
  </picture>
</h1>

BlowupZoo is an open, Polymath-style collaboration to understand how singularities in different differential equations
are related. We compare classical and recent results on blowup and nonuniqueness to find mechanisms and proof ideas
that carry from one equation to another. We use mathematical analysis, rigorous computation, formal verification in
Lean and AI to study these connections and investigate new problems.

The project is inspired by Terence Tao's [Math 2.0](https://terrytao.wordpress.com/2026/10/10/math-2-0/): with proofs
becoming abundant, we formalize them and write them out in words to understand them more deeply, and to find what
follows from them.

**Paper.** Our paper
[*Formalizing Leray–Hopf Nonuniqueness for the Unforced Navier–Stokes Equations*](https://arxiv.org/abs/2612.04720)
(arXiv:2612.04720) is about the Lean proof of level 8. Its certificate programs, verification scripts and build logs
are archived on Zenodo ([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)).

## What is in BlowupZoo

**The zoo** lists results and open questions with their sources, hypotheses and Lean status. **The ladder** has Lean
proofs, from the ODE $u' = u^p$ to nonuniqueness of Leray–Hopf solutions, and conditional results. This is what Lean
proves, on the ladder and beside it:

- **Navier–Stokes with a force.** For every viscosity $\nu > 0$, a smooth initial velocity and a smooth force with no
  global smooth solution: on $\mathbb{R}^3$ none of bounded energy, and on the torus none that is periodic. The
  statements are worded after alternatives (C) and (D) of the Clay problem, and the proof is OpenAI's
  ([`NavierStokes/`](NavierStokes/README.md)). Whether they settle the prize problem is for the Clay Institute to judge.
- **Navier–Stokes nonuniqueness.** One initial velocity on $\mathbb{R}^3$ with infinitely many Leray–Hopf solutions on
  $[0, 1]$, without any force. Lean proves Theorem 1 of Hou, Wang and Yang as the paper prints it, its last sentence
  included, because the Prodi–Serrin uniqueness theorem that this sentence rests on is proved as well, in the library
  `NavierStokesNonuniquenessExact`. The library of level 8, `NavierStokesNonuniqueness`, takes that theorem as a
  hypothesis for the sentence ([`NavierStokes/Nonuniqueness/`](NavierStokes/Nonuniqueness/README.md)). How it was
  checked, with the commits, commands, axioms and Comparator results, is in
  [`VERIFICATION.md`](NavierStokes/Nonuniqueness/VERIFICATION.md).
- **Navier–Stokes without a force.** The blowup that Alpöge and Buckmaster claim, on $\mathbb{R}^3$ and on the torus.
  The Lean proof is their own Lean package, included with their permission and ported to Lean v4.37.0. Their profile
  and its certificate have not been released yet, so the fifteen conditions can't be checked in Lean yet
  ([`NavierStokes/Unforced/`](NavierStokes/Unforced/README.md)).
- **Elliptic systems and Hilbert's 19th problem.** De Giorgi's 1968 example, in every dimension $n \ge 3$: a weak
  solution of a linear elliptic system with bounded measurable coefficients that is not continuous. So the theorem of
  De Giorgi and Nash, which settled Hilbert's 19th problem for one unknown function, has no analogue for systems. His
  coefficients are discontinuous at the origin, so his integrand is not one of the analytic ones that Hilbert asked
  about. Lean also proves that the map $x/\lvert x\rvert$ of Giusti and Miranda is not continuous and satisfies the
  Euler equations of an integral whose integrand is analytic in the map and its gradient; that it minimizes the
  integral is not proved here ([`Elliptic/`](Elliptic/README.md)).
- **Euler.** Blowup without a force on $\mathbb{R}^3$, from OpenAI's proof ([`Euler/`](Euler/README.md)), and on the
  torus, by Alpöge, Buckmaster and Coiculescu ([`Euler/Torus/`](Euler/Torus/README.md)). Blowup with a smooth force
  on $\mathbb{R}^3$, by Alpöge and Buckmaster ([`EulerBlowup/`](EulerBlowup/README.md)). For the inviscid, unforced
  3D axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall, Chen and Hou's theorems are
  implications: from the stated bounds they give stability and blowup for smooth data with axial reflection symmetry
  ([`EulerBlowup/Boundary/`](EulerBlowup/Boundary/README.md)).
- **Boussinesq.** For the inviscid 2D Boussinesq equations on $\mathbb{R}^2$, blowup with a smooth force, by Alpöge
  and Buckmaster, from an explicit datum ([`AffineCore/`](AffineCore/README.md)) and for every buoyancy constant
  $\kappa > 0$ ([`BoussinesqBlowup/`](BoussinesqBlowup/README.md)). For the inviscid, unforced 2D Boussinesq equations in the upper
  half-plane, Chen and Hou's theorems give stability and blowup under stated bounds; the vorticity is odd and the
  temperature even in the horizontal coordinate ([`BoussinesqBlowup/Boundary/`](BoussinesqBlowup/Boundary/README.md)).
  For the [whole-plane question](https://lean-dojo.github.io/BlowupZoo/zoo/boussinesq-2d-open.html),
  [`BoussinesqWholePlane/`](BoussinesqWholePlane/README.md) constructs a smooth finite-energy solution on
  $\mathbb{R}^2$ without external forcing. The velocity and temperature gradient norms at the origin both tend
  to infinity in finite time. AI systems produced the proof and companion under human direction. The argument
  has not been peer reviewed. In the upper half-plane, [`BoussinesqHalfPlane/`](BoussinesqHalfPlane/README.md) proves
  without hypotheses that one smooth, compactly supported, symmetric datum has a classical solution of finite energy
  whose vorticity has supremum tending to infinity in finite time. Uniqueness is not stated. The solution is the
  restriction of a reflected whole-plane solution, with zero vorticity on the wall, so this is not the boundary
  scenario of Chen and Hou and it does not discharge the bounds of their theorems.
  It was produced in the same way and has not been peer reviewed either.
- **Classical examples and one-dimensional models.** The ODE $u' = u^p$ ([`PowerODE/`](PowerODE/README.md)), the inviscid
  Burgers equation ([`Burgers/`](Burgers/README.md)), the heat equation with source $u^2$ on an interval ([`Heat/`](Heat/README.md))
  and wave equations with a power source ([`Wave/`](Wave/README.md)), and four one-dimensional models of the Euler
  equations: the vortex stretching model ([`Stretching/`](Stretching/README.md)), the generalized Constantin–Lax–Majda
  model with $a = 1/2$ ([`GeneralizedCLM/`](GeneralizedCLM/README.md)), the De Gregorio model
  ([`DeGregorio/`](DeGregorio/README.md)) and the Hou–Luo model on the circle ([`HouLuo/`](HouLuo/README.md)).

## Chen–Hou Part I

The five theorems are implications. Theorems 1, 3 and 4 concern the inviscid, unforced 2D Boussinesq equations in
the upper half-plane, with vorticity odd and temperature even across the vertical axis. Theorems 2 and 5 concern the
inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall; initially the
swirl is even and the angular vorticity odd in the axial coordinate.

Lean proves what follows **if** the profile, velocity estimates and numerical bounds satisfy the stated conditions.
Their inputs include Part II's lemmas, the authors' code checks and stored tables, and technical conditions. Eleven
comparisons remain open: testing the sign of a margin on a cell, bin or pair is not a proof that the margin bounds
the physical expression throughout it (see [the authors' code, issue 7](https://github.com/jiajiechen94/Matlab_codes_Euler_singularity/issues/7)).
Neither these comparisons nor the existence of a profile satisfying every hypothesis are conclusions of the five theorems.

The [planar statements](BoussinesqBlowup/Boundary/Statement.lean) quantify the computed profile, the finite-rank
data and the budgets. The [cylinder statements](EulerBlowup/Boundary/Statement.lean) also assume that the profile's
dilation rate is positive.

### Corrections to the boundary theorems

The constants and weights of an earlier transcription are corrected against Chen–Hou Part I, Appendix C. There are
two coupled nonlinear modes, not three. The middle term in the order-zero Hölder weight is $\tfrac12 r^{-1/2}$,
not $\tfrac12 r^{-1}$, and the first scalar scale is $308/5$, not $61$. The profile stores the computed stream
before the correction in (7.12), and the bounds use budgets for the stopped profile. In the cylinder the
additional assumption is positivity of the spatial dilation rate, rather than a vector of mode allowances.

Of the 6,986 earlier boundary declaration occurrences, 3,573 have the same types and tracked dependencies;
2,264 retain their direct signatures but depend on a changed declaration. Another 754 differ in type text or
universe parameters, 234 have no namesake in Part I, and 136 have the same type text but different direct
fingerprints. For 17 the name alone does not identify a unique declaration, and for eight no pair of fingerprints
is available. These counts include generated declarations; they do not count mathematical theorems lost.

Of the 234 without a namesake in the corrected source, 16 survive as consequences, including the two finite-time
reconstructions and the weighted integral bounds. Another 26 retain their public types. Three retain their names
but change statement: the residual sum runs over two modes, and the strain-flow and derivative bounds use the
corrected tables. The other 150 earlier statements are removed, as are 39 generated members, equations and
subproofs in their earlier form. In particular, the blowup argument now derives an interior vorticity floor; it
does not assume an observation above $200 E_*$.

<details>
<summary>Earlier boundary statements, by name</summary>

Names below are relative to `Boussinesq.BoundaryBlowup` or `Euler.BoundaryBlowup`.

Seven Boussinesq fields are now theorems. To use them directly, import the indicated module
under `BoussinesqBlowup.Boundary`:

- `Stability.VelocityModes`: `FiniteRankData.Spec.approximation` also needs the profile hypothesis `P.Spec`.
- `FiniteRank.Corrections`: `SpaceTimeSpec.odd`, `SpaceTimeSpec.even` and `SpaceTimeSpec.vanishes` follow from the two corrections to the computed modes.
- `Analysis.EnergyControl`: `VelocityCertificates.functional_le` follows from the integral representation and kernel bound.
- `Stability.PoissonErrorSplit` and `Stream.ProfileStream`: `FrozenProfile.Spec.poissonError_vanishes` and `FrozenProfile.Spec.streamFunction_regular`, respectively, follow from the profile estimates.

Two Euler theorems keep their names but not their old hypotheses. Under `EulerBlowup.Boundary`,
`Blowup.FiniteTime` supplies `stability_of_certificates`: the cylinder condition no longer takes a
mode allowance, and the conclusion quantifies the cutoff. `Stability.FiniteRankVorticityBound` supplies
`finiteRankVorticityBound_of_certificates`: the estimate now uses the space-time budget rather than
a separate mode-vorticity certificate.

**Corollaries (16).**

- Boussinesq · `FiniteRankData.SeparatedSolution`: `intervalIntegrable_localEvolutionResidual`.
- Boussinesq · `FrozenProfile`: `IsNonlocalBound`, `abs_modifiedBadTerm_mul_le_add`.
- Boussinesq · `FrozenProfile.IsNonlocalBound`: `mono`.
- Boussinesq · `FrozenProfile.Spec`: `isSmoothToBoundary_strainRange`.
- Boussinesq · `VelocityApproximation.IsRemainderBound`: `isNonlocalBound`.
- Boussinesq: `finiteTimeBlowup_of_rescaled`, `modeNorm_integral_mul_le`, `weightedHolder_integral_mul_le`,
  `weightedNorm_integral_mul_le`.
- Euler · `IsProfileVelocityComparison`: `abs_le_of_foot`.
- Euler: `finiteTimeBlowup_of_isGlobalWallSolution`, `halfPlaneFields`, `rpow_neg_two_le`, `temperatureLevel`,
  `temperatureLevel_le`.

**Kept (26).**

- Boussinesq · `FrozenProfile.IsBootstrapState`: `dominates`, `split`, `strainCutoffEta`, `strainCutoffOmega`,
  `strainEta`, `strainOmega`.
- Boussinesq · `NonlinearTableBudget`: `derivativeMax`, `gradientMax`.
- Boussinesq · `NonlinearTableCertificates`: `gradientMax_ge`, `strainFreeGradient_ge`, `velocity_ge`.
- Boussinesq · `ResidualCertificates`: `axis`, `poissonNorm`.
- Boussinesq · `SeparatedPairBudget`: `separation`.
- Boussinesq · `SeparatedPairCertificates`: `cover`, `farFactor_pos`, `inner_nonneg`, `separation_pos`.
- Boussinesq · `VelocityEstimates`: `velocityRemainder`.
- Euler · `TwoPointComparisons`: `gapRate`, `gapRateMixed`, `planarTail`, `tendency`, `tendencyPoint`, `transport`,
  `velocity`.

**Replaced under the same name (3).**

- Boussinesq · `FiniteRankData.SeparatedSolution`: `enorm_iteratedFDeriv_localResidualOperator_le`.
- Boussinesq · `NonlinearTableCertificates`: `derivativeMax_ge`, `strainFlow_ge`.

**Deleted in their earlier form (150).**

- Boussinesq · `BoxCertificates`: `bounded`, `dampAxis_le`, `dampDecay_le`, `dampGrow_le`, `dampHolder_le`,
  `linearAxis`, `linearDecay`, `linearGrow`, `linearHolder`, `nonlinearAxis`, `nonlinearDecay`, `nonlinearGrow`.
- Boussinesq · `Budgets`: `residualOperatorBound`.
- Boussinesq · `Certificates`: `finiteRankNonlinear_relax`, `localEvolution`, `strain`,
  `strainNonlinear_le_mul_budgetBound`.
- Boussinesq · `FarFieldBudget`: `axisNonlocal`, `axisRemainder`, `decayNonlocal`, `decayRemainder`, `growNonlocal`,
  `growRemainder`, `linearAxis`, `linearDecay`, `linearGrow`, `nonlinearAxis`, `nonlinearDecay`, `nonlinearGrow`,
  `strainFreeGradient`, `transportRatio`.
- Boussinesq · `FarFieldCertificates`: `axisLinearBound_le`, `decayLinearBound_le`, `forcing`, `growLinearBound_le`,
  `nonlocal`, `remainder`, `velocity`.
- Boussinesq · `FarPairCertificates`: `linear`, `spatialRate_nonneg`, `velocity`, `velocityGradient`.
- Boussinesq · `FiniteRankData.SeparatedSolution`: `duhamelSum_omega_le`,
  `enorm_iteratedFDeriv_localResidualOperator_le_of_certificates`, `modeNorm_localResidualOperator_le`.
- Boussinesq · `FiniteRankData.Spec`: `strainSpec`.
- Boussinesq · `FiniteRankData`: `abs_localResidualOperator_le_of_bounds`,
  `modeNorm_localResidualOperator_le_of_bounds`.
- Boussinesq · `ForcingBudget`: `vorticityNonlocal`.
- Boussinesq · `FrozenProfile.Spec`: `abs_nonlinearFunctional_perturbation_lt`.
- Boussinesq · `FrozenProfile`: `holderScale_mul_abs_localResidual_sub_le`.
- Boussinesq · `LocalEvolutionBounds`: `residual_le`.
- Boussinesq · `LocalEvolutionBudget`: `residual`.
- Boussinesq · `NonlinearHolderBudget.Dominates`: `localResidual`, `residualOperator`.
- Boussinesq · `NonlinearHolderBudget`: `localResidual`, `relax_localResidual`, `relax_residualOperator`,
  `residualOperator`.
- Boussinesq · `NonlinearTableCertificates`: `finiteVelocityIncrement_ge`, `finiteVelocity_ge`,
  `strainFlowIncrement_ge`, `transportRatio_ge`.
- Boussinesq · `NonlinearTableInputs`: `poissonHolder`.
- Boussinesq · `NumericalBounds`: `forcing_nonneg`, `holderLocalResidual_ge`, `holderResidualOperator_ge`,
  `localEvolutionBounds`, `nonlinearHolder_box`, `nonlinearHolder_far`, `nonlinearHolder_separated`, `nonlinearTables`,
  `poissonVelocity_ge`, `profilePoint`, `residual`, `residualOperator_ge`, `strainBounds`.
- Boussinesq · `PoissonErrorBudget`: `holderRegion`, `holderSingular`, `region`, `singular`.
- Boussinesq · `PoissonErrorCertificates`: `holderRegion`, `holderSingular`, `region`, `singular`.
- Boussinesq · `ResidualBudget`: `holder`.
- Boussinesq · `ResidualCertificates`: `holder`.
- Boussinesq · `ScalarBudget`: `strainCoupling`.
- Boussinesq · `ScalarData`: `residualXi`.
- Boussinesq · `ScalarInequalities`: `coupling`, `nonlinearMode_le`, `nonlinearMode_xi`.
- Boussinesq · `SeparatedPairBudget`: `BoxCondition`, `FarCondition`, `baseTotal`, `boxDampingGap`, `boxPoint`,
  `boxRatio`, `crossRatio`, `farBase`, `farDamping`, `farDampingGap`, `farPoint`, `farRatio`, `gapDamping`,
  `gapModulus`, `nonlinearPoint`, `offDiagonal`, `otherTerm`, `pointTotal`, `velocityLipschitz`.
- Boussinesq · `SeparatedPairCertificates`: `box`, `boxCondition`, `far`, `farCondition`, `holder_le`, `nonneg`,
  `offDiagonal_le`, `partner_le`, `velocityLipschitz`.
- Boussinesq · `SpaceTimeBounds`: `finiteRankPart_lt`.
- Boussinesq · `SpaceTimeBudget`: `jump`.
- Boussinesq · `SpaceTimeSpec`: `initial_vanishes`, `residual_vanishes`, `stream`.
- Boussinesq · `StrainBounds`: `linear_le`, `nonlinear_le`, `strainNonlinear_nonneg`.
- Boussinesq: `StrainCertificates`, `StrainSpec`, `nonlinearModeBound`, `poissonQuotientBound`.
- Boussinesq · `StrainCertificates`: `abs_strainAtOrigin_le`, `abs_strainAtOrigin_le_of_bounds`, `nonlinear_relax_le`.
- Boussinesq · `StrainSpec`: `linear_aemeasurable`.
- Boussinesq · `VelocityEstimates`: `nonlocalBound`, `of_velocity`.
- Euler · `CylinderCertificates`: `modeVorticity`.
- Euler · `IsAdmissibleData`: `swirl`.
- Euler: `ModeVorticityCertificates`, `nonlinearModeBound_le`, `nonlinearModeBound_pos`.
- Euler · `ModeVorticityCertificates`: `abs_le`, `nonneg`, `sourceNorm_le`.
- Euler · `SplitHistory.IsComparisonPoint`: `nonlinearCoefficient_sub`.
- Euler · `SplitHistory.IsSupportedHistory`: `abs_nonlinearFunctional_le`, `abs_nonlinearFunctional_lt`.
- Euler · `SplitHistory`: `nonlinearCoefficient_sub_nonlinearFunctional`.

</details>

## Explore BlowupZoo

The easiest way in is probably the [website](https://lean-dojo.github.io/BlowupZoo/). A few things you can do there:

- [The zoo](https://lean-dojo.github.io/BlowupZoo/zoo/index.html). Browse results by equation family and follow links between related
  proofs and open problems. [Open the Lean map](https://lean-dojo.github.io/BlowupZoo/zoo/index.html#map-view).
- [The ladder](https://lean-dojo.github.io/BlowupZoo/ladder/index.html). Read the statements and expositions in order, from a scalar
  ODE to fluid equations. [Statement sheets (PDF)](https://lean-dojo.github.io/BlowupZoo/sheets/ladder-sheets.pdf).
- [Proof graphs](https://lean-dojo.github.io/BlowupZoo/proofs/index.html). Trace a theorem back to its Lean declarations, analytic
  estimates and numerical certificates. Open a proof graph or a ladder level to vary its constants.
- [Results not yet formalized](https://lean-dojo.github.io/BlowupZoo/open/index.html). Find an open entry and see which formalized results and
  proof techniques it can build on.

## Build and run

Install [elan](https://github.com/leanprover/elan) and Git. Elan reads [`lean-toolchain`](lean-toolchain) and selects Lean
`v4.37.0`. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies.

```sh
git clone https://github.com/lean-dojo/BlowupZoo.git
cd BlowupZoo
lake exe cache get
lake build PowerODE
```

I'd start with `PowerODE` (about a minute), or any other library named in [`lakefile.lean`](lakefile.lean). A plain `lake build` builds every
level of the ladder except level 8, and still includes large numerical certificates.
`lake build NavierStokesNonuniqueness` checks level 8. The default build checks numerical certificates in Lean's kernel.
Every certificate is checked in exact arithmetic by default. `cega` can also do its interval arithmetic in IEEE
binary64, or any other IEEE format, with one option (`weak.cega.arithmetic`), and every proof is still checked by
Lean's kernel. In binary64, 431 of the 451 modules of levels 1 to 7 that call `cega` build, at about the same speed
as in exact arithmetic. The other 20 state bounds that no binary format can reach (they are attained exactly at a
point such as 1/784). With `weak.cega.floatFallback` on, those few are checked in exact arithmetic instead, and all
451 build. On a sample of 20 modules, binary32 and binary128 build all 20 too. Level 8 runs in both modes, both
constructions, and every certificate passes. There the option changes only the enclosures of real expressions, like
$\pi^2\le9.8697$; the big certificates are exact integer and rational tests either way.

Every certificate, those written `cega [fast]` included, is checked in Lean's kernel. The profile
`lake build -R -Kcertificates=fast` is still accepted and checks the same way: outside the kernel these certificates
would run in Lean's interpreter, which is slower here than the kernel (176 s against 9 s on one certificate we timed).

Module texts, `lakefile.lean` and READMEs name the Python scripts and the `scripts/` files that wrote a certificate or
print its axioms. Those tools are kept out of the public repository, which holds the library only, and no build step
runs them. The programs that wrote the certificates of level 8, the axiom scripts of `scripts/` and the build and
Comparator logs of the two machines that checked level 8 are archived on Zenodo ([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)).

### Inspect the first theorem

[`PowerODE.blowup`](PowerODE/Blowup.lean) proves the exact lifespan of $u' = u^p$ for $p > 1$ and positive initial
data. The module also proves that the blowup time lies between $3.3635$ and $3.3636$ when $p = 5/4$ and $u(0) = 2$.
From the repository root, print the two theorem statements and inspect the axioms of the first theorem.

```sh
printf '%s\n' \
  'import PowerODE.Blowup' \
  '#check PowerODE.blowup' \
  '#check PowerODE.blowupTime_five_quarters_two' \
  '#print axioms PowerODE.blowup' | lake env lean --stdin
```

### Use BlowupZoo from another Lean project

In a project using Lean and Mathlib `v4.37.0`, add this to `lakefile.lean`.

```lean
require BlowupZoo from git "https://github.com/lean-dojo/BlowupZoo.git" @ "main"
```

Run `lake update BlowupZoo` and `lake exe cache get` in that project, then import the modules you need, for example
`import PowerODE.Blowup`.

## Proofs and libraries

We'd really encourage you to read the papers next to the Lean. The website has the proofs written out in words, and an
overlay viewer that puts a paper and its formalization side by side: click a passage and you see the Lean declarations
that prove it. The viewer is built on Jack McCarthy's
[Literature Links](https://github.com/mathlib-initiative/literature-links), a really nice small format for linking a
passage of a paper to a Lean declaration. The proof graphs show where each estimate enters, and having all these
cases in one place makes it much easier to compare assumptions, or to reuse an argument for another equation (which
is rather the point of the zoo :)).

Under the hood, BlowupZoo builds on our other libraries: [PDEAtlas](https://lean-dojo.github.io/PDEAtlas/) for the
PDE analysis, [SymLean](https://lean-dojo.github.io/SymLean/) for symbolic computation and certified calculations, and
[FloatLib](https://lean-dojo.github.io/FloatLib/) for verified floating-point and interval arithmetic.

You don't have to take our word for any of this. To check that a Lean solution proves the stated theorems, run a
[comparator challenge](ComparatorChallenges/README.md#running-a-challenge) in a fresh clone: Comparator checks the
statements, the definitions and the axioms, and Lean's kernel checks the proofs in the build. `lake comparator` also
replays the proofs in the kernel; for the three challenges of level 8 we ran a patched comparator without that replay
([VERIFICATION.md](NavierStokes/Nonuniqueness/VERIFICATION.md#6-comparator)). You'll need Bubblewrap, with `bwrap` on
your `PATH`. FWIW, the Navier–Stokes challenge is a large build.

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/NavierStokes.json
```

<details>
<summary>Lean folders and main theorems by level</summary>

| Level | Equation | Folder | Main theorems |
| ---: | --- | --- | --- |
| 0 | the ODE $u' = u^p$, $p > 1$ | [`PowerODE/`](PowerODE/README.md) | [`PowerODE.blowup`](PowerODE/Blowup.lean) |
| 1 | the inviscid Burgers equation | [`Burgers/`](Burgers/README.md) | [`Burgers.gradient_blowup`](Burgers/Blowup.lean) |
| 2 | the heat equation with source $u^2$ on an interval | [`Heat/`](Heat/README.md) | [`Heat.blowup`, `Heat.lifespan_le`](Heat/Blowup.lean) |
| 2.5 | wave equations with a power source | [`Wave/`](Wave/README.md) | [`Wave.levine`, `Wave.lifespan_le`, `Wave.john`, `Wave.levine_unbounded`, `Wave.john_unbounded`](Wave/Blowup.lean) |
| 3 | the vortex stretching model | [`Stretching/`](Stretching/README.md) | [`Stretching.blowup`](Stretching/Blowup.lean) |
| 3.5 | the generalized Constantin–Lax–Majda model with $a = 1/2$ | [`GeneralizedCLM/`](GeneralizedCLM/README.md) | [`GeneralizedCLM.blowup`](GeneralizedCLM/Blowup.lean) |
| 4 | the De Gregorio model | [`DeGregorio/`](DeGregorio/README.md) | [`DeGregorio.blowup`](DeGregorio/Outline.lean) |
| 4.5 | the Hou–Luo model on the circle | [`HouLuo/`](HouLuo/README.md) | [`HouLuo.blowup`, `HouLuo.lifespan_lt`, `HouLuo.exists_blowup`](HouLuo/Blowup.lean) |
| 5 | the forced, inviscid 2D Boussinesq equations on $\mathbb{R}^2$ from an explicit datum | [`AffineCore/`](AffineCore/README.md) | [`forced_boussinesq_affine_core_blowup`](AffineCore/Solution.lean) |
| 5 | the forced, inviscid 2D Boussinesq equations on $\mathbb{R}^2$ | [`BoussinesqBlowup/`](BoussinesqBlowup/README.md) | [`boussinesq_smooth_force_blowup`](BoussinesqBlowup/Solution.lean) |
| 6 | the forced 3D Euler equations on $\mathbb{R}^3$ | [`EulerBlowup/`](EulerBlowup/README.md) | [`euler_smooth_force_blowup`](EulerBlowup/Solution.lean) |
| 6 | the unforced 3D Euler equations on $\mathbb{R}^3$ | [`Euler/`](Euler/README.md) | [`Euler.exists_compact_smooth_euler_singularity`](Euler/Comparator/Solution.lean) |
| 6 | the unforced 3D Euler equations on the torus | [`Euler/Torus/`](Euler/Torus/README.md) | [`TorusEuler.finiteTimeSingularity`](Euler/Torus/FiniteTimeSingularity.lean) |
| 6.5 | Inviscid, unforced 2D Boussinesq equations in the upper half-plane with horizontal reflection symmetry ([conditional](BoussinesqBlowup/Boundary/README.md)) | [`BoussinesqBlowup/Boundary/`](BoussinesqBlowup/Boundary/README.md) | [`Boussinesq.BoundaryBlowup.blowupFromBounds`, `stabilityFromBounds`, `finiteRankStabilityFromBounds`](BoussinesqBlowup/Boundary/Outline.lean) |
| 6.5 | Inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall and axial reflection symmetry ([conditional](EulerBlowup/Boundary/README.md)) | [`EulerBlowup/Boundary/`](EulerBlowup/Boundary/README.md) | [`Euler.BoundaryBlowup.blowupFromBounds`, `stabilityFromBounds`](EulerBlowup/Boundary/Outline.lean) |
| 7 | the forced 3D Navier–Stokes equations on $\mathbb{R}^3$ and on the torus | [`NavierStokes/`](NavierStokes/README.md) | [`NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic`](NavierStokes/Comparator/Solution.lean) |
| 8 | nonuniqueness for the unforced 3D Navier–Stokes equations on $\mathbb{R}^3$ | [`NavierStokes/Nonuniqueness/`](NavierStokes/Nonuniqueness/README.md) | [`NavierStokes.nonuniqueness`](NavierStokes/Nonuniqueness.lean) |
| 9 | the unforced 3D Navier–Stokes equations on $\mathbb{R}^3$ and on the torus (proved in Lean from a certificate that is not released yet, [the fifteen conditions](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/unforced-navier-stokes.html)) | [`NavierStokes/Unforced/`](NavierStokes/Unforced/README.md) | [`NavierStokes.Unforced.breakdown_of_extendedCertificate`, `NavierStokes.Unforced.breakdown_of_cellSystem`, `NavierStokes.Unforced.clay_of_cellSystem`](NavierStokes/Unforced/Outline.lean) |

</details>

## Contributing

We'd love help with any of this: new results, conjectures, alternative arguments, expositions, formalizations. The
[open entries](https://lean-dojo.github.io/BlowupZoo/open/index.html) list concrete problems and estimates that are
waiting for someone. Issues and pull requests are very welcome, and [`CONTRIBUTING.md`](CONTRIBUTING.md) says how to
contribute, by hand or with an agent, and the quality passes that every contribution goes through.

## Citing

Cite the original result and any Lean development you use. For the proof of level 8, please cite our paper
[*Formalizing Leray–Hopf Nonuniqueness for the Unforced Navier–Stokes Equations*](https://arxiv.org/abs/2612.04720) (arXiv:2612.04720) as well.

```bibtex
@misc{blowupzoo,
  author       = {Robert Joseph George and Changhe Yang and Peicong Song and Thomas Y. Hou and Anima Anandkumar},
  title        = {{BlowupZoo}: Singularity Formation in Differential Equations},
  year         = {2026},
  howpublished = {\url{https://github.com/lean-dojo/BlowupZoo}},
  note         = {Lean v4.37.0}
}
```

## Credits

- The forced Boussinesq, affine-core and forced Euler proofs come from Levent Alpöge and Tristan Buckmaster's
  [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean). The manuscripts are
  [*Blowup for the Boussinesq equations with smooth forcing*](https://cims.nyu.edu/~tristanb/boussinesq.pdf) and
  [*Blowup for the Euler equations with smooth forcing*](https://cims.nyu.edu/~tristanb/euler.pdf) (2026).
- The forced Navier–Stokes proof, the unforced Euler proof on $\mathbb{R}^3$ and most of `Core/` come from OpenAI's
  [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler). The papers are
  [*Finite time blowup for Navier–Stokes*](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)
  and [*Finite time blowup for the Euler equation*](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)
  (2026).
- The statement files [`ComparatorChallenges/NavierStokes.lean`](ComparatorChallenges/NavierStokes.lean) and
  [`ComparatorChallenges/Euler.lean`](ComparatorChallenges/Euler.lean), and the `Comparator/Definitions.lean` files of
  `NavierStokes/` and `Euler/`, are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).
  The Navier–Stokes statements follow alternatives (C) and (D) of C. L. Fefferman's
  [official problem description](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf) for the Clay
  Mathematics Institute.
- The unforced Euler proof on the torus comes from
  [EulerBlowupPublic](https://github.com/mcoiculescu/EulerBlowupPublic) of Levent Alpöge, Tristan Buckmaster and Matei
  P. Coiculescu, for their paper
  [*Finite-Time Singularity Formation for the Three-Dimensional Euler Equations*](https://github.com/mcoiculescu/EulerBlowupPublic/blob/36d39611/manuscript/paper.pdf)
  (2026); the Lean code follows
  [the version that the authors froze on 18 November 2026](https://github.com/mcoiculescu/EulerBlowupPublic/blob/36d39611/frozen-manuscript/paper.pdf).
  Nine files of `Euler/Torus/` adapt declarations of an earlier Lean development, whose notice is in
  [`Euler/Torus/NOTICE.ccpoint-lean`](Euler/Torus/NOTICE.ccpoint-lean).
- Level 9 is the Lean package of Alpöge and Buckmaster in
  [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) (folder `lean/`, commit ad53419), for their paper
  [*Finite-time blow-up for the Navier–Stokes equations*](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)
  (2026).
- The torus proof and the level 9 package are included with the permission of their authors (20 November 2026) and
  ported to Lean v4.37.0.
- The unforced Boussinesq proof on $\mathbb{R}^2$ comes from
  [boussinesq-whole-plane](https://github.com/aravindkarthigeyan/boussinesq-whole-plane) of aravindkarthigeyan (commit
  e2a9024), written with OpenAI Codex and ported to Lean v4.37.0. It adapts to the plane the mechanism of successive
  shears of Xi Chen, Hedong Hou and Haoling Xiang,
  [*On finite-time blow-up of the 2D inviscid Boussinesq equations*](https://hexagonmath.org/abs/2611.00792)
  (hexagon:2611.00792v1, 2026), whose domain is the torus. The unforced proof in the upper half-plane was contributed
  by aravindkarthigeyan too, uses the whole-plane library and adapts the same mechanism.
- The De Gregorio and nonuniqueness proofs come from PDEAtlas and start from data published by Chen, Hou and Huang and
  by Hou, Wang and Yang, and I'm glad they did; [NOTICE](NOTICE) and [provenance.json](DeGregorio/Profiles/provenance.json)
  record the data. The papers are
  [*On the finite time blowup of the De Gregorio model for the 3D Euler equations*](https://doi.org/10.1002/cpa.21991)
  (Comm. Pure Appl. Math. 74 (2021)) and
  [*Nonuniqueness of Leray–Hopf solutions to the unforced incompressible 3D Navier–Stokes Equation*](https://arxiv.org/abs/2509.25116v3)
  (2025), with [the data of Hou, Wang and Yang](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness). The De
  Gregorio profile is included with the permission of its authors (28 November 2026).
- The proofs written here follow the papers that their READMEs cite. Among them are
  [Kaplan](https://doi.org/10.1002/cpa.3160160307) for the heat equation,
  [Levine](https://doi.org/10.1090/S0002-9947-1974-0344697-2) and [John](https://doi.org/10.1007/BF01647974) for the wave
  equations, [Constantin, Lax and Majda](https://doi.org/10.1002/cpa.3160380605) for the vortex stretching model,
  [Lushnikov, Silantyev and Siegel](https://arxiv.org/abs/2010.01201v2) for the generalized model,
  [Choi, Hou, Kiselev, Luo, Šverák and Yao](https://arxiv.org/abs/1407.4776v2) for the Hou–Luo model, and Chen and Hou
  ([Part I](https://arxiv.org/abs/2210.07191v4) and [Part II](https://arxiv.org/abs/2305.05660v3)) for the boundary
  blowup. For elliptic systems, [De Giorgi](https://zbmath.org/?q=an:0155.17603) and
  [Giusti and Miranda](https://zbmath.org/?q=an:0155.44501) are stated as later papers report them.
- Open models did a good part of the work here. We used SAIR's [Open Math Harness](https://openmathmodel.org) with
  Kimi, Inkling and DeepSeek to find and prove some of the equations of the ladder and to write their proofs in words,
  and Claude Code, Codex and ChatGPT for the heavy formalizations. [AI_USAGE.md](AI_USAGE.md) says more.
- The overlay viewer of the website, which links passages of the papers to their Lean declarations, uses Jack
  McCarthy's [Literature Links](https://github.com/mathlib-initiative/literature-links), with
  [PDF.js](https://github.com/mozilla/pdf.js) and [KaTeX](https://katex.org).
- Everything is built on [Mathlib](https://github.com/leanprover-community/mathlib4),
  [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) (Lake package `PDEAtlas`; the module docs still call it LeanPDE, its old name),
  [SymLean](https://github.com/lean-dojo/SymLean) and [FloatLib](https://github.com/lean-dojo/FloatLib).

Thank you all for making your work open.

## License

Apache License 2.0 ([LICENSE](LICENSE)), except the torus Euler proof in `Euler/Torus/` and the level 9 package in
`NavierStokes/Unforced/`, which are included with the permission of their authors, whose repositories state no
license for them. The numerical data in `DeGregorio/Profiles/` and `NavierStokes/Nonuniqueness/` come from folders
that state no license, and [NOTICE](NOTICE) records the terms under which they are included. NOTICE also records where
each part comes from, who holds its copyright, and the licenses of the dependencies.
