# BlowupZoo: finite-time blowup and nonuniqueness for the fluid equations in Lean

This repository proves in Lean 4 that smooth solutions of the equations of incompressible fluids can stop being
smooth after a finite time, and that weak solutions of the Navier–Stokes equations need not be unique. The fluid has a
velocity u and a pressure p on ℝ³ with ∂ₜu + (u·∇)u + ∇p = νΔu + f and ∇·u = 0, where ν ≥ 0 is the viscosity and f
is an outside force. With ν = 0 these are the Euler equations, and with ν > 0 the Navier–Stokes equations.

We prove finite-time blowup from smooth data for the forced and the unforced Euler equations and for the forced
Navier–Stokes equations, blowup for the forced Boussinesq system in the plane and for the De Gregorio model, and
nonuniqueness of Leray–Hopf solutions of the Navier–Stokes equations without a force.

|  | Smooth force | No force |
| --- | --- | --- |
| Euler (ν = 0) | proved (Alpöge and Buckmaster) | proved (OpenAI) |
| Navier–Stokes (ν > 0) | proved (OpenAI) | open |

The forced Navier–Stokes theorems are alternatives (C) and (D) of Fefferman's description of the Clay problem, whose
breakdown alternatives allow a force. What we check is that Lean's kernel accepts their proofs against statements
adapted from Formal Conjectures, and whether they settle the prize problem is for the Clay Institute to judge. The
Euler equations are outside that problem, and blowup for the Navier–Stokes equations without a force is open.

* [Site](https://robertboy18.github.io/BlowupZoo/): a reading of each proof next to its Lean code, with the
  excerpts, the module maps and the certificate counts. The same pages are in [`docs/`](docs/index.html)
* [Statement sheets](docs/sheets/index.html): each main theorem set against the theorem of its source, clause by
  clause, with a grade and a reason for every clause
* [Proofs in words](literature/README.md#proofs-in-words): the two theorems that follow OpenAI's papers, each
  proved in words for mathematicians, step by step, with the key Lean statements in an appendix
* [PDEAtlas](https://github.com/Robertboy18/PDEAtlas): our library of partial differential equations, which the
  proofs are built on. Its Lake package is still called `LeanPDE`, and the module docs here use that name
* [SymLean](https://github.com/Robertboy18/SymLean): our computer algebra system, whose `cas` and `cega` tactics do
  the calculations and the numerical bounds

Most of these proofs rest on large numerical computations, and I wanted every step from the published data to the
theorem checked by Lean, all in one place. The Lean proofs come from three places, and I'm grateful to their authors:
Levent Alpöge and Tristan Buckmaster wrote the forced Boussinesq and Euler proofs, OpenAI wrote the forced
Navier–Stokes and unforced Euler proofs, and the De Gregorio and nonuniqueness proofs come from our library PDEAtlas,
following the papers of Chen, Hou and Huang and of Hou, Wang and Yang. We moved the first two onto SymLean and
PDEAtlas, put everything in one Lake package on one version of Lean and Mathlib, and added seven model problems that
lead up to the fluid equations.

## Example

Here are the forced Navier–Stokes theorems as the statement file
[`NavierStokes.lean`](ComparatorChallenges/NavierStokes.lean) states them, without their `sorry` proofs:

```lean
/-- (C) Breakdown of Navier–Stokes solutions on ℝ³. -/
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p)

/-- (D) Breakdown of Navier–Stokes Solutions on ℝ³/ℤ³. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
```

(C) says that for every viscosity ν > 0 there are smooth divergence-free data and a smooth force on ℝ³, all of whose
derivatives decay faster than any power, from which no global smooth solution with bounded energy exists. (D) says the
same on the torus ℝ³/ℤ³. The library proves both under these names, and
[Comparator](https://github.com/leanprover/comparator) is the tool that checks that a library proves exactly the
theorems of a statement file. The [reproducibility page](docs/reproducibility.html) says how to run it and when it
last ran.

## Blowup and nonuniqueness

A solution of the Euler or Navier–Stokes equations that starts from a smooth velocity stays smooth for some time.
Blowup means that it stops being smooth at a finite time T, while some measure of how steep the flow is becomes
infinite as t approaches T. For the Euler equations that measure is the vorticity ω = curl u, which says how fast the
fluid turns about each point. Beale, Kato and Majda proved that a smooth Euler solution continues past T whenever
∫₀ᵀ M(t) dt is finite, where M(t) is the largest value of |ω(t, x)| over x, so both Euler theorems prove that this
integral is infinite. A force can feed energy into the fluid, so forced blowup is easier to arrange, but the forces
here are smooth, and those of Alpöge and Buckmaster vanish outside a fixed ball and stay bounded with all their
derivatives up to T.

Nonuniqueness is a different question. Leray proved in 1934 that every divergence-free initial velocity of finite
energy has a weak solution of the Navier–Stokes equations for all time, one that satisfies the equations after
integration against smooth test functions and whose energy does not grow. Hou, Wang and Yang found an initial
velocity with infinitely many of these Leray–Hopf solutions, without a force.

Most of the proofs also need numerical facts, such as an eigenvalue in a given interval. Lean proves them with
certificates: data in the source and a check that the kernel runs in exact arithmetic on integers and rationals.

## What it covers

The proofs form one ladder of Lake libraries, from an ordinary differential equation at level 0 to the Navier–Stokes
equations at level 8. Levels 0 to 3.5 are model problems in which you can follow the blowup by hand, and
level 4.5, a model of the 3D Euler equations at the boundary, is also proved by hand.

| Level | Equation | Folder | Main theorem |
| ---: | --- | --- | --- |
| 0 | the ODE u' = uᵖ, p > 1 | [`PowerODE/`](PowerODE) | [`PowerODE.blowup`](PowerODE/Blowup.lean) |
| 1 | Burgers' equation | [`Burgers/`](Burgers) | [`Burgers.gradient_blowup`](Burgers/Blowup.lean) |
| 2 | the heat equation with source u² on an interval | [`Heat/`](Heat) | [`Heat.blowup`, `Heat.lifespan_le`](Heat/Blowup.lean) |
| 2.5 | wave equations with a power source | [`Wave/`](Wave) | [`Wave.levine`, `Wave.lifespan_le`, `Wave.john`, `Wave.levine_unbounded`, `Wave.john_unbounded`](Wave/Blowup.lean) |
| 3 | the vortex stretching model | [`Stretching/`](Stretching) | [`Stretching.blowup`](Stretching/Blowup.lean) |
| 3.5 | the generalized Constantin–Lax–Majda model with a = 1/2 | [`GeneralizedCLM/`](GeneralizedCLM) | [`GeneralizedCLM.blowup`](GeneralizedCLM/Blowup.lean) |
| 4 | the De Gregorio model | [`DeGregorio/`](DeGregorio) | [`DeGregorio.blowup`](DeGregorio/Outline.lean) |
| 4.5 | the Hou–Luo model on the circle | [`HouLuo/`](HouLuo) | [`HouLuo.blowup`, `HouLuo.lifespan_lt`, `HouLuo.exists_blowup`](HouLuo/Blowup.lean) |
| 5 | forced Boussinesq from an explicit datum | [`AffineCore/`](AffineCore) | [`forced_boussinesq_affine_core_blowup`](AffineCore/Solution.lean) |
| 5 | forced Boussinesq | [`BoussinesqBlowup/`](BoussinesqBlowup) | [`boussinesq_smooth_force_blowup`](BoussinesqBlowup/Solution.lean) |
| 6 | forced Euler | [`EulerBlowup/`](EulerBlowup) | [`euler_smooth_force_blowup`](EulerBlowup/Solution.lean) |
| 6 | unforced Euler | [`Euler/`](Euler) | [`Euler.exists_compact_smooth_euler_singularity`](Euler/Comparator/Solution.lean) |
| 7 | forced Navier–Stokes | [`NavierStokes/`](NavierStokes) | [`NavierStokes.Comparator.navier_stokes_breakdown_R3` and `_periodic`](NavierStokes/Comparator/Solution.lean) |
| 8 | Navier–Stokes nonuniqueness | [`NavierStokes/Nonuniqueness/`](NavierStokes/Nonuniqueness) | [`NavierStokes.nonuniqueness`](NavierStokes/Nonuniqueness.lean) |

- **Level 0.** For p > 1 and u₀ > 0 the solution of u' = uᵖ, u(0) = u₀ blows up at T = u₀¹⁻ᵖ/(p − 1), and every
  solution on a closed interval [0, T'] has T' < T and is the explicit one.
- **Level 1.** For a bounded C¹ datum whose slope has a negative minimum m, the characteristic solution of
  uₜ + u uₓ = 0 solves it for 0 < t < T = −1/m, and its slope blows up as t approaches T. For T' > T, no function
  that is C¹ near every point of the strip 0 ≤ t ≤ T' solves the equation there and takes the datum at t = 0.
- **Level 2.** uₜ − uₓₓ = u² on (0, L) with zero boundary values has no global solution from a datum g ≥ 0 whose
  moment η₀ against the first Dirichlet eigenfunction, normalized to integral one, exceeds its eigenvalue λ = (π/L)².
  This is Kaplan's argument, and `Heat.lifespan_le` bounds the lifespan by λ⁻¹ log(η₀/(η₀ − λ)).
- **Level 2.5.** For p > 1 and n ≥ 1, compactly supported data g, h on ℝⁿ with negative energy ∫ ½(h² + |∇g|²) −
  |g|ᵖ⁺¹/(p + 1) have no arbitrarily long classical solutions of uₜₜ − Δu = |u|ᵖ⁻¹u, and when ∫gh > 0 a solution on
  [0, T) has T ≤ 2∫g²/((p − 1)∫gh). This is Levine's concavity argument. In ℝ³ and for 1 < p < 1 + √2, John's theorem
  excludes arbitrarily long solutions of uₜₜ − Δu = |u|ᵖ from compactly supported data g ∈ C³, h ∈ C² with ∫g ≥ 0 and
  ∫h > 0, however small. In ℝ³ these solutions exist where the power is C² (p > 2 in the first equation, 2 ≤ p < 1 +
  √2 in the second), so each theorem gives a maximal classical solution with a finite lifespan. For smooth compactly
  supported data and the smooth powers, uₜₜ − Δu = u³ with negative energy and uₜₜ − Δu = u² with ∫g ≥ 0, ∫h > 0 have
  a unique solution that is smooth on [0, T) with T < ∞ and unbounded on every strip [a, T) × ℝ³. That is a statement
  about the limit superior of the supremum norm, not about its limit. The explicit data are multiples of the C³ bump
  (1 − |x|²/R²)₊⁴ and of the smooth bump equal to exp(−1/(1 − |x|²/R²)) for |x| < R and to zero outside. From u = uₜ =
  100 times the smooth bump with R = 1, the solution of uₜₜ − Δu = u³ is unbounded near a time T ≤ 1.
- **Level 3.** For A, c > 0 the vortex stretching model ωₜ = (Hω)ω of Constantin, Lax and Majda, with H the Hilbert
  transform, has an explicit solution from −Ax/(x² + c²) whose velocity stays bounded while the vorticity and the
  velocity gradient at the origin blow up at T = 2c/A.
- **Level 3.5.** With half of De Gregorio's advection, ωₜ + ½ u ωₓ = uₓ ω, uₓ = Hω, the model still has an explicit
  solution: for K, b₀ > 0 and real x₀ the vorticity −2Ky/(y² + b²)², with y = x − x₀ and b = (b₀³ − 3Kt/8)^(1/3), for
  t < T = 8b₀³/(3K). This is Theorem 2 of Lushnikov, Silantyev and Siegel, and uₓ = Hω holds at every point, with H
  their principal value. For t < T the maximum of |ω| is √3 w(t), the velocity gradient at x₀ is (8/3) w(t) and the
  energy ∫u² is (4πK/3) w(t), where w(t) = 1/(T − t) is the level 0 solution of w' = w² from 3K/(8b₀³). The vorticity
  is exactly self-similar with length scale (T − t)^(1/3); the member K = √(3/8) has Chen's profile (2.2).
- **Level 4.** De Gregorio added advection to that model: ωₜ + u ωₓ = uₓ ω, uₓ = Hω. By Theorem 1 of Chen, Hou and
  Huang, there are smooth, odd, compactly supported data whose solution blows up at a finite T, while in rescaled
  variables the vorticity converges to a compactly supported profile. We start from the profile they published.
- **Level 4.5.** Luo and Hou's model of the flow at the wall couples the vorticity to a transported temperature: ωₜ +
  u ωₓ = θₓ, θₜ + u θₓ = 0, uₓ = Hω, with period L. Section 4 of Choi, Hou, Kiselev, Luo, Šverák and Yao proves their
  Theorem 2.1 in the periodic case: smooth data with ω₀ and θ₀ₓ odd and nonnegative on [0, L/2] and I₀ = ∫₀^{L/2}
  (θ₀(x) − θ₀(0)) cot(πx/L) dx > 0 have no smooth global solution. `HouLuo.blowup` formalizes that proof. The
  exclusion of smooth global solutions is Theorem 2.1. The exclusion of every global solution with ω of class C¹ and θ
  of class C², which `HouLuo.blowup` states, is this formalization of Section 4. `HouLuo.exists_blowup` is Theorem 2.1
  as the paper states it, with smooth data of period L. `HouLuo.lifespan_lt` adds a bound that the theorem does not
  state: a solution on [0, T] has T < 2L√(√3/I₀), which is below 4.67 for sin(2πx) and 1 − cos(2πx) with L = 1. The
  proof is by hand: I' ≥ J and J' ≥ (2/L²) I², from the kernel of the velocity (Lemma 4.1) and the sign of a quadratic
  form of the vorticity (Lemma 4.2).
- **Level 5.** For every buoyancy constant κ > 0 there are smooth, compactly supported data and a smooth force
  vanishing outside a fixed ball for which the planar Boussinesq system has a classical solution on [0, T) whose
  temperature stays bounded while its gradient and the vorticity become unbounded as t → T. The affine-core theorem
  proves the same with κ = 1 from an explicit datum with velocity zero, and the theorem for every κ follows from it:
  multiplying the temperature and its force by a constant changes κ and keeps the flow.
- **Level 6.** There are a smooth force and a smooth, compactly supported initial velocity for which the Euler
  equations on ℝ³ have a classical solution on [0, T), an axisymmetric ring with swirl, with ∫₀ᵀ M(t) dt = ∞.
  Without a force, Theorem 1.1 of OpenAI's Euler paper gives such a velocity whose solution has a maximal lifespan
  T* ≤ 1, bounded energy, a C¹ norm that is unbounded as t → T*, and an infinite integral of M up to T*.
- **Level 7.** The theorems of the [example](#example), from Theorem 1.1 and Corollary 10.6 of OpenAI's paper.
- **Level 8.** `NavierStokes.nonuniqueness` is Theorem 1 of Hou, Wang and Yang: a compactly supported divergence-free
  datum, smooth away from the origin and in L^q for every q < 3, from which the Navier–Stokes equations on ℝ³ without
  force have infinitely many distinct suitable Leray–Hopf solutions on [0, 1], each smooth for 0 < t ≤ 1. The
  certificates place the unstable eigenvalue of the paper's self-similar profile at μ in (0.105, 0.12).

Here is level 4 as its statement file states it:

```lean
theorem deGregorio_blowup :
    ∃ w₀ : ℝ → ℝ, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧
      ∃ T > 0, ∃ w : ℝ → ℝ → ℝ, IsClassicalSolution T w ∧ (∀ x, w x 0 = w₀ x) ∧
        ∃ Ω : ℝ → ℝ, ∃ cl cω : ℝ,
          IsExpandingAsymptoticallySelfSimilarSingularity T w Ω cl cω ∧
          scalingExponent cl cω = -1 ∧ HasCompactSupport Ω ∧ ∃ Ω', HasH1Derivative Ω Ω'
```

The other theorems are in the statement files, and [ComparatorChallenges/README.md](ComparatorChallenges/README.md)
states every theorem in words. That file is kept as recorded, so it calls SymLean by its former name LeanCAS and
predates the license comment on the Alpöge–Buckmaster files. Each proof of levels 4 to 7 starts at its
`Outline.lean`, and the [book](book/README.md) explains the Alpöge–Buckmaster and OpenAI proofs.

The [site](https://robertboy18.github.io/BlowupZoo/) also has the [PDF overlay](docs/overlay/index.html) of our own
ladder text and of the paper of Hou, Wang and Yang, which shows the linked Lean declarations on the pages of the
PDFs.

At levels 5, 6 and 7 the default libraries prove six steps differently from the proofs they started from: by a
shorter route, or, for Lemma 3.2 of the Euler paper, with budgets that no longer bound the derivatives of the
pressure Hessian. The original proofs are still here, as the libraries `BoussinesqBlowupOriginal`, `EulerOriginal`
and `NavierStokesOriginal`, which `lake build` builds only when you name them. The
[reproducibility page](docs/reproducibility.html#original-proofs) lists the six steps with both proofs, their
sizes, and which of the original theorems are the same propositions as the default ones.

## Standards

You don't have to read the proofs to trust them. You read eight statement files, 1,453 lines that import only
Mathlib, and you run Lean. Its kernel checks the other 2.4 million lines of proofs and numerical certificates.

- Every main theorem depends only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.
  Outside comments, the only `sorry`s are the placeholder proofs of the statement files, which no module imports.
- The statement files in [`ComparatorChallenges/`](ComparatorChallenges) state the theorems of levels 4 to 8. Each
  imports only Mathlib and defines every notion its theorems use. Levels 0 to 3.5 and 4.5 have no statement file,
  so there you read the statement in the level's `Blowup.lean` and the PDEAtlas definitions it names, such as
  `odeSolution` and `NormBlowsUpAt`.
- The numerical facts are proved with certificates: data in the source and a check that the kernel runs in exact
  arithmetic on integers and rationals. The default build checks every certificate in the kernel and trusts no
  compiled code.
- The [statement sheets](docs/sheets/index.html) set each main theorem against its source clause by clause, and
  [`literature/`](literature/README.md) links the theorems and definitions that come from public papers to the
  passages they state, in the [Literature Links](https://github.com/mathlib-initiative/literature-links) format.
  Whether a statement file says what its paper says is still for a reader to judge; the sheets are there to make
  that reading short.
- The proof libraries build with Mathlib's standard set of linters and with warnings as errors. The limit on the
  length of a line is off for the generated certificate tables and for the original proofs, and 19 files switch one
  linter off for themselves. Every one of the 12,999 library modules starts with a doc that says what it proves.

## Using and checking BlowupZoo

BlowupZoo builds with Lean v4.35.0 and Mathlib v4.35.0. To build on a level, add
`require BlowupZoo from git "https://github.com/Robertboy18/BlowupZoo.git" @ "main"` to your `lakefile.lean` and
import its module, for example `import DeGregorio.Outline`. To check a level, clone the repository and run
`lake exe cache get` and then `lake build DeGregorio`, with the name of the level's folder in the table above
(`NavierStokesNonuniqueness` for level 8). Don't run `lake update`: the manifest pins every dependency. Only Mathlib
comes prebuilt, and the build is the check: it runs every proof and every numerical certificate through Lean's
kernel. That makes it slow, and I'm fine with that, because I'd rather wait for the kernel than trust compiled code.
The [reproducibility page](docs/reproducibility.html) has the build time of every level, the commands that print
the axioms, the data files of level 8, the search for escape hatches, Comparator and the original proofs.

## Limitations

- We don't prove blowup for the Navier–Stokes equations without a force, the open entry of the table.
- In the forced theorems the force is part of the construction: some smooth force and some smooth datum lead to
  blowup, not a given force. In (C) and (D) the initial velocity of the construction is zero.
- The nonuniqueness theorem is about one datum, smooth away from the origin and in L^q for q < 3, and about suitable
  Leray–Hopf solutions. It does not say that a smooth datum can have several Leray–Hopf solutions.
- The build can't check that a statement file says what its paper says; you check that. The upstream records in
  `ComparatorChallenges/*.yaml` mark the Boussinesq and affine-core files as not yet reviewed by their maintainer, say
  that Levent Alpöge read the forced Euler file, and mark OpenAI's two files as self-assessed.

## Related work

- Elgindi proved finite-time blowup for the Euler equations on ℝ³ with C^(1,α) velocities, below our smoothness
  ([Ann. of Math. 194, 2021](https://doi.org/10.4007/annals.2021.194.3.2)).
- Chen and Hou proved blowup for the 2D Boussinesq and 3D Euler equations from smooth data in a domain with a
  boundary, with a computer-assisted proof that is not checked in a proof assistant
  ([arXiv:2210.07191](https://arxiv.org/abs/2210.07191),
  [Multiscale Model. Simul. 23, 2025](https://doi.org/10.1137/23M1580395)).
- Córdoba and Martínez-Zoroa started the multiscale constructions of forced blowup that Alpöge and Buckmaster
  continue, for Euler ([arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1)), for IPM
  ([arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3)) and, with Laín-Sanclemente, for Boussinesq
  ([Adv. Math. 480, 2025](https://doi.org/10.1016/j.aim.2025.110480)).
- Alpöge, Buckmaster and Coiculescu extended the IPM construction to smooth forcing
  ([arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1)).
- Buckmaster and Vicol proved nonuniqueness of weak solutions of Navier–Stokes outside the Leray–Hopf class
  ([Ann. of Math. 189, 2019](https://doi.org/10.4007/annals.2019.189.1.3)).
- Albritton, Brué and Colombo proved nonuniqueness of Leray solutions with a force, which Hou, Wang and Yang remove
  ([Ann. of Math. 196, 2022](https://doi.org/10.4007/annals.2022.196.1.3)).
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) formalizes the Clay problem statement
  that our Navier–Stokes statement file adapts.

## Credits

The Boussinesq, affine-core and forced Euler proofs come from Levent Alpöge and Tristan Buckmaster's
[fluid_lean](https://github.com/tristanbuckmaster/fluid_lean), the forced Navier–Stokes and unforced Euler proofs and
`Core/` from OpenAI's [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler), and the Navier–Stokes
and Euler challenge statements are adapted from Formal Conjectures. Thank you all for making your work open.

The De Gregorio and nonuniqueness proofs come from PDEAtlas and start from data published by Chen, Hou and Huang and
by Hou, Wang and Yang, and I'm glad they did. The De Gregorio profile is the file `w8000.mat` of the MATLAB codes of
Chen, Hou and Huang; [provenance.json](DeGregorio/Profiles/provenance.json) records the files, their SHA-256 hashes
and how each value was read, and no license for them. The nonuniqueness data come from
[HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness), and
[NOTICE](NOTICE) records the commit and the terms under which they are included.

Everything here is built on four libraries:

- [Mathlib](https://github.com/leanprover-community/mathlib4) (The mathlib Community, "The Lean mathematical library",
  [CPP 2020](https://doi.org/10.1145/3372885.3373824)).
- [PDEAtlas](https://github.com/Robertboy18/PDEAtlas): the partial-derivative calculus of every proof, the general
  theorems behind the model problems of levels 0 to 4.5, and much of the De Gregorio, Navier–Stokes and
  nonuniqueness analysis.
- [SymLean](https://github.com/Robertboy18/SymLean), our computer algebra system: `cas` proves derivatives, integrals
  and identities, `cega` proves bounds on boxes, and its interval arithmetic carries the De Gregorio and
  nonuniqueness certificates.
- [FloatLib](https://github.com/lean-dojo/FloatLib), through SymLean: the certified enclosures behind the `cega`
  bounds and the binary64 format in which the De Gregorio proof replays the published profile.

## License

The repository is distributed under the Apache License 2.0 ([LICENSE](LICENSE)), and [NOTICE](NOTICE) records where
each part comes from and who holds its copyright. Lean 4, Mathlib, PDEAtlas, SymLean, Comparator and lean4export are
distributed under the Apache License 2.0, and FloatLib under the MIT License.

## References

- OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf) (2026).
- OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf) (2026).
- C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics Institute,
  [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
- J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D Euler equations*,
  Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350, [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3), whose numbering the Lean names follow.
- P. Constantin, P. D. Lax and A. Majda, *A simple one-dimensional model for the three-dimensional vorticity
  equation*, Comm. Pure Appl. Math. 38 (1985), no. 6, 715–724,
  [doi:10.1002/cpa.3160380605](https://doi.org/10.1002/cpa.3160380605).
- S. De Gregorio, *On a one-dimensional model for the three-dimensional vorticity equation*, J. Stat. Phys. 59
  (1990), no. 5–6, 1251–1263, [doi:10.1007/BF01334750](https://doi.org/10.1007/BF01334750).
- T. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced incompressible 3D Navier–Stokes
  Equation*, [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2) (2026).
- J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*,
  Comm. Math. Phys. 94 (1984), no. 1, 61–66, [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349).
- J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934), 193–248,
  [doi:10.1007/BF02547354](https://doi.org/10.1007/BF02547354).
