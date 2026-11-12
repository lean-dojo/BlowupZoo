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

You don't have to read the proofs to trust them. You read eight statement files, 1,453 lines that import only
Mathlib, and you run Lean. Its kernel checks the other 2.4 million lines of proofs and numerical certificates, and
every main theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Most of these proofs rest on large numerical computations, and I wanted every step from the published data to the
theorem checked by Lean, all in one place. The Lean proofs come from three places, and I'm grateful to their authors:
Levent Alpöge and Tristan Buckmaster wrote the forced Boussinesq and Euler proofs, OpenAI wrote the forced
Navier–Stokes and unforced Euler proofs, and the De Gregorio and nonuniqueness proofs come from our library LeanPDE,
following the papers of Chen, Hou and Huang and of Hou, Wang and Yang. We moved the first two onto SymLean and
LeanPDE, put everything in one Lake package on one version of Lean and Mathlib, and added four model problems that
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
same on the torus ℝ³/ℤ³. To check them, build their level, 1.7 hours of module build time (an estimated quarter of an
hour on 8 cores), and ask for the axioms:

```sh
lake exe cache get
lake build NavierStokes
printf 'import NavierStokes.Comparator.Solution\n#print axioms NavierStokes.Comparator.navier_stokes_breakdown_R3\n#print axioms NavierStokes.Comparator.navier_stokes_breakdown_periodic\n' | lake env lean --stdin
```

```
'NavierStokes.Comparator.navier_stokes_breakdown_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.Comparator.navier_stokes_breakdown_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Comparator](#comparator) then checks that these are exactly the theorems of the statement file.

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

## What you need to trust

- the eight statement files in [`ComparatorChallenges/`](ComparatorChallenges), 1,453 lines, 545 of them outside
  comments. Each imports only Mathlib, defines every notion its theorems use, and states them with a `sorry` proof,
  the format that [Comparator](https://github.com/leanprover/comparator) expects;
- the Mathlib definitions they use: the real numbers, Euclidean space, derivatives, integrals, Lᵖ norms and limits;
- Lean's kernel, with the three axioms above.

| Statement file | Lines | Outside comments | Theorems | Written by |
| --- | ---: | ---: | --- | --- |
| [`AffineCore.lean`](ComparatorChallenges/AffineCore.lean) | 279 | 85 | `forced_boussinesq_affine_core_blowup` | Alpöge and Buckmaster |
| [`BoussinesqBlowup.lean`](ComparatorChallenges/BoussinesqBlowup.lean) | 88 | 65 | `boussinesq_smooth_force_blowup` | Alpöge and Buckmaster |
| [`EulerBlowup.lean`](ComparatorChallenges/EulerBlowup.lean) | 75 | 54 | `euler_smooth_force_blowup` | Alpöge and Buckmaster |
| [`Euler.lean`](ComparatorChallenges/Euler.lean) | 186 | 80 | `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity` | OpenAI |
| [`NavierStokes.lean`](ComparatorChallenges/NavierStokes.lean) | 286 | 84 | `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic` | OpenAI, from Formal Conjectures |
| [`DeGregorioBlowup.lean`](ComparatorChallenges/DeGregorioBlowup.lean) | 152 | 45 | `DeGregorioBlowup.deGregorio_blowup` | us, from the paper |
| [`DeGregorioBlowupExtended.lean`](ComparatorChallenges/DeGregorioBlowupExtended.lean) | 211 | 69 | `DeGregorioBlowup.deGregorio_blowup_extended` | us, from the paper |
| [`NavierStokesNonuniqueness.lean`](ComparatorChallenges/NavierStokesNonuniqueness.lean) | 176 | 63 | `NavierStokes.nonuniqueness` | us, from the paper |

OpenAI's two files are the challenge files of NavierStokesAndEuler, unchanged. Alpöge and Buckmaster's three are the
`Challenge.lean` files of fluid_lean with an eight-line license comment added at the top and no other change. We
wrote the other three from the papers, and their docstrings say how we read each phrase. The folder
[`literature/`](literature/README.md) links the theorems and definitions that come from public papers to the passages
they state, in the [Literature Links](https://github.com/mathlib-initiative/literature-links) format, and
[`pdf-overlay/`](literature/README.md#the-pdf-overlay) shows them on the pages of the PDFs.

You can skip everything else, because the kernel checks it: about 11,700 Lean files of proofs and certificates, and
the libraries LeanPDE, SymLean and FloatLib. Levels 0 to 3 have no statement files, so there you read the statement in
the level's `Blowup.lean` and the LeanPDE definitions it names, such as `odeSolution` and `NormBlowsUpAt`.

## What it covers

The proofs form one ladder of Lake libraries, from an ordinary differential equation at level 0 to the Navier–Stokes
equations at level 8. Levels 0 to 3 are model problems in which you can follow the blowup by hand.

| Level | Equation | Folder | Main theorem |
| ---: | --- | --- | --- |
| 0 | the ODE u' = uᵖ, p > 1 | [`PowerODE/`](PowerODE) | [`PowerODE.blowup`](PowerODE/Blowup.lean) |
| 1 | Burgers' equation | [`Burgers/`](Burgers) | [`Burgers.gradient_blowup`](Burgers/Blowup.lean) |
| 2 | the heat equation with source u² on an interval | [`Heat/`](Heat) | [`Heat.blowup`, `Heat.lifespan_le`](Heat/Blowup.lean) |
| 3 | the vortex stretching model | [`Stretching/`](Stretching) | [`Stretching.blowup`](Stretching/Blowup.lean) |
| 4 | the De Gregorio model | [`DeGregorio/`](DeGregorio) | [`DeGregorio.blowup`](DeGregorio/Outline.lean) |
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
- **Level 3.** For A, c > 0 the vortex stretching model ωₜ = (Hω)ω of Constantin, Lax and Majda, with H the Hilbert
  transform, has an explicit solution from −Ax/(x² + c²) whose velocity stays bounded while the vorticity and the
  velocity gradient at the origin blow up at T = 2c/A.
- **Level 4.** De Gregorio added advection to that model: ωₜ + u ωₓ = uₓ ω, uₓ = Hω. By Theorem 1 of Chen, Hou and
  Huang, there are smooth, odd, compactly supported data whose solution blows up at a finite T, while in rescaled
  variables the vorticity converges to a compactly supported profile. We start from the profile they published.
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

I also wrote a reading of each proof next to its Lean code, with the excerpts, module maps and certificate
counts. Those pages are in [`docs/`](docs/index.html), which is also the site
[robertboy18.github.io/BlowupZoo](https://robertboy18.github.io/BlowupZoo/). The site has the
[statement sheets](docs/sheets/index.html), which match each main theorem with its source clause by clause, and the
[PDF overlay](docs/overlay/index.html) of our own ladder text and of the paper of Hou, Wang and Yang.
`python3 scripts/site_check.py --repo .` checks that the site needs nothing outside `docs/` and that its source links
open existing lines of the `main` branches.

## Original and default proofs

At levels 5, 6 and 7 the default libraries prove some steps differently from the proofs they started from: by a
shorter route, or, for Lemma 3.2, with budgets that no longer bound the derivatives of the pressure Hessian. The
original proofs are still here, as three Lake libraries that `lake build` builds only when you name them:
`BoussinesqBlowupOriginal`, `EulerOriginal` and `NavierStokesOriginal`, in the folder `Original/` of each level. For
each step the `Original` library has a theorem proved by the original route, under a name in `Original`. After the
theorem name it has the text of the default theorem. For three of the seven theorems it is also the proposition of
the default theorem. The other four are the original statements: they are about original definitions that differ
from the default ones. The last column says which.

| Level | Step | Default proof | Original proof | Theorem of the `Original` library | Its statement and the default one |
| ---: | --- | --- | --- | --- | --- |
| 5 | [`boussinesq_smooth_force_blowup`](BoussinesqBlowup/Solution.lean) | from the affine-core theorem at κ = 1, by multiplying the temperature and its force by a constant ([`Outline.lean`](BoussinesqBlowup/Outline.lean), [`Rescaling.lean`](BoussinesqBlowup/Rescaling.lean)) | a tower of layers in the plane, each a stage of a reduced system whose landing windows are certified by interval arithmetic on eight cells | `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` | the same proposition; every definition under it is in [`BoussinesqBlowup/Main.lean`](BoussinesqBlowup/Main.lean), which both libraries import |
| 6 | the viscous correction of Lemma 3.3 | a continuation of the mild solution one Sobolev order higher, from a tame bound on the source | heat maximal regularity | `Euler.Original.exists_global_gevrey_correction` | the same proposition |
| 6 | the scalar estimates of §4.4 and §4.5 | one Liouville normal form and the Sturm comparison of LeanPDE | three separate arguments: growth, inversion and the relative propagator | `Euler.Original.exists_geometry` | the same proposition |
| 6 | Lemma 3.2 | momentum forms: the Jacobi equation, a hypothesis of both proofs, removes the pressure Hessian from the forms, so the budgets bound `F` and `F_t` only; the pointwise upper bound on the Hessian is still needed, for coercivity ([`Euler/Transverse.lean`](Euler/Transverse.lean), implementation notes) | forms that contain the pressure Hessian, with budgets that also bound the derivatives of the Hessian of every order and, for the mean inverse, of the initial velocity gradient | `Euler.Original.mean_grade_profile_bounds`, `Euler.Original.transverse_corrector_time_bound` | the original statements, over the original budgets: `Euler.MeanPacketProvider.Budget` with its `SobolevData`, and `Euler.TransversePacketJoin.Budget`, which also takes the history data as a parameter, with their cost functions |
| 7 | the tilt of the loop of Lemma C.1 | an explicit tilt built from the Poisson kernel | an exponential tilt whose variance is solved for | `NavierStokes.Original.family_joint_contDiffOn` | the original statement, about the original tilt `NavierStokes.TrueConeLoop.seedTilt` |
| 7 | the agreement of the charts of a correction state | three fields of the state: mean velocity, mean pressure, velocity oscillation | all seven fields, which also proves that the errors and the axis alias agree | `NavierStokes.Original.state_runInvariant` | the original statement, about the original seven-field `NavierStokes.PhysicalResidualNaturality.StateOn` and the invariant `NavierStokes.SelectedCycleCoherence.Coherent` built on it; the run itself is built with the default tilt |

"The same proposition" was checked on the Lean terms, not on the text: a script compared 64-bit fingerprints of the
two statements and of the type and, for a definition, the value of every declaration of this repository that they
mention, directly or through other declarations, and found them equal. For the two Euler theorems some of these
declarations are made a second time, unchanged, in `Original` modules (137 of 449 and 65 of 68).

At level 5 the original library proves the main theorem. At levels 6 and 7 it proves the steps that changed, and the
main theorems are proved once, by the default libraries. The next table has the sizes, measured on this tree. The
original modules that differ are those whose default module is gone or differs from them in code; the default
modules that differ are these default modules and the new ones. Lines are all lines of their files; the build time
is the sum of the times Lake reported for these modules in the build described [below](#building-and-checking). For
Lemma 3.2 and for the charts, the default modules above the step that only follow the changed structures (42 and 3
modules) are not counted and have no original copy. The last two columns are the whole `Original` library of the
step: the original modules that differ and the original modules that import them.

| Level | Step | Original: modules | lines | build | Default: modules | lines | build | `Original` library: modules | lines |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | `boussinesq_smooth_force_blowup` | 744 | 218,448 | 4.1 h | 177 | 69,245 | 38 min | 961 | 316,479 |
| 6 | the viscous correction of Lemma 3.3 | 34 | 4,511 | 7.2 min | 22 | 3,458 | 3.6 min | 96 | 11,943 |
| 6 | the scalar estimates of §4.4 and §4.5 | 17 | 6,193 | 3.1 min | 15 | 5,150 | 1.9 min | 45 | 11,718 |
| 6 | Lemma 3.2 | 32 | 5,274 | 6.9 min | 33 | 5,502 | 6.1 min | 105 | 17,045 |
| 7 | the tilt of the loop of Lemma C.1 | 3 | 1,988 | 0.3 min | 2 | 1,226 | 0.2 min | 4 | 2,212 |
| 7 | the agreement of the charts of a correction state | 18 | 12,153 | 4.0 min | 18 | 11,424 | 3.8 min | 135 | 76,110 |

The level 5 theorem imports 1,003 modules of this repository with 339,013 lines by the original route (5.4 h of module
build time) and 1,177 modules with 340,532 lines by the default route (2.3 h); 1,115 of these are modules of the
affine-core library, which its own theorem needs anyway. Without `Original/`, the folder `BoussinesqBlowup/` went from
1,008 files and 339,298 lines to 441 files and 190,055 lines; what is left is the statement, the proof from the
affine-core theorem, and the planar machinery that the affine-core and forced Euler proofs use. The three `Original`
libraries together have 1,346 files and 435,507 lines.

A module of an `Original` library is the module of the original proof, with `Original` added to the names of the
modules it imports from the same library. Apart from the seven theorems it keeps the declaration names of the original
proof. So default and `Original` modules clash: Lean rejects an import that declares a name a second time
(`environment already contains ...`).

- An `Original` module cannot be imported together with the default module of the same path when the two, or modules
  they import, declare a common name. 760 of the 1,346 `Original` modules have a default module of the same path. 756
  of these pairs declare a common public name themselves, three more clash through their imports, and one pair,
  `Euler.Mean.Variational.FormGevrey` and its original, can be imported together.
- `BoussinesqBlowupOriginal` copies planar modules that `AffineCore` and `EulerBlowup` import in their default
  version, so `BoussinesqBlowup.Original.Solution` cannot be imported together with `AffineCore.Solution` or
  `EulerBlowup.Solution`.
- The two steps of level 7 clash with each other: `NavierStokes.Original.Actual` imports the default modules of the
  tilt (`NavierStokes.Analysis.Parametric.Rephase`, `NavierStokes.Analysis.Smooth.Families.Loop`,
  `NavierStokes.Profiles.Cone.TrueLoop`), so `NavierStokes.Original.state_runInvariant` is about the run built with
  the default tilt, and the module cannot be imported together with `NavierStokes.Original.Profiles.Cone.TrueLoop`.
  That is why the tilt has its own axiom script.
- The other six `Original` theorems can be imported together, and `scripts/PrintAxiomsOriginal.lean` does so.
- No default module imports an `Original` one.

To check the original proofs:

```sh
lake build BoussinesqBlowupOriginal EulerOriginal NavierStokesOriginal
lake env lean scripts/PrintAxiomsOriginal.lean
lake env lean scripts/PrintAxiomsOriginalTilt.lean
```

The two scripts print the axioms of the seven theorems of the table, and each depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs Lean `v4.35.0` from
[`lean-toolchain`](lean-toolchain). Mathlib is pinned at `v4.35.0` and `lake-manifest.json` pins every other
dependency, so don't run `lake update`. Download Mathlib's prebuilt files, then build a level:

```sh
lake exe cache get
lake build DeGregorio
```

Only Mathlib comes prebuilt. LeanPDE, SymLean, FloatLib and this package are built from source, and the build is the
check: it checks every proof and every numerical certificate in Lean's kernel. That makes it slow, and I'm fine with
that, because I'd rather wait for the kernel than trust compiled code. Lake builds only what a level imports:

| Level | `lake build` target | Modules of this repository | Module build time, summed |
| ---: | --- | ---: | ---: |
| 0 | `PowerODE` | 1 | 4 s |
| 1 | `Burgers` | 2 | 22 s |
| 2 | `Heat` | 1 | 15 s |
| 3 | `Stretching` | 1 | 5 s |
| 4 | `DeGregorio` | 666 | 1.4 h |
| 5 | `AffineCore` | 1,176 | 2.3 h |
| 5 | `BoussinesqBlowup` | 1,556 | 4.0 h |
| 6 | `EulerBlowup` | 885 | 6.5 h |
| 6 | `Euler` | 1,610 | 2.9 h |
| 7 | `NavierStokes` | 683 | 1.7 h |
| 8 | `NavierStokesNonuniqueness` | 6,676 | 80.6 h |
| 5 | `BoussinesqBlowupOriginal` | 1,003 | 5.4 h |
| 6 | `EulerOriginal` | 772 | 1.6 h |
| 7 | `NavierStokesOriginal` | 490 | 1.3 h |

The times are sums of the build times that Lake reported (its lines `Built M (t)`) for the modules of this repository
that a target needs, with the certificates checked in the kernel, on a shared 96-core machine with 8 workers for each
build, on 12 November 2026. A module that was built more than once counts with its first build. LeanPDE, SymLean,
FloatLib and Mathlib were already built and are not counted. The four build commands of levels 0 to 7 took 13 minutes
for `PowerODE Burgers Heat Stretching DeGregorio Core ComparatorChallenges`, 19 minutes for `AffineCore`, 46 minutes
for `Euler NavierStokes EulerOriginal NavierStokesOriginal` and 95 minutes for `BoussinesqBlowup
BoussinesqBlowupCertificates EulerBlowup BoussinesqBlowupOriginal`, each after the ones before it. Level 8 was built
between 09:40 and 18:44 UTC, in one build slot of 8 workers until 13:00 and in two after that, with pauses and with
other builds in one of the slots at times. Plain `lake build` builds the fourteen default libraries, about
95 hours of module time, but you don't need level 8 to check the others.

The largest process that was measured used about 8 GB of memory: the maximum resident set size, 7,894,232 kB of
1,024 bytes (7.5 GiB), that `/usr/bin/time -v lake build` reported for the last part of the build of 11 November 2026,
which compiled 5,000 modules of level 8 and 32 of level 7 with 24 workers. So lower `LEAN_NUM_THREADS` on a machine
with little memory per core.
`lake build -R -Kcertificates=fast` evaluates the `cega [fast]` certificates with compiled code instead, which also
trusts Lean's compiler, and builds into `.lake/build-fast`. `-Kcertificates=kernel` switches back.

### Data files

Some certificates of the nonuniqueness proof are natural numbers of up to 1.4 million bits. We compute them once and
store them in [`NavierStokes/Nonuniqueness/Data/`](NavierStokes/Nonuniqueness/Data), 17,805 files and 315 MB. The
source writes such a number as `precomputed% size hash t`, where `t` says how it is computed, and `precomputed%` reads
the value from its file after checking the size and hash. The kernel checks every theorem about the value, so a file
can only supply a number. `python3 scripts/precomputed.py verify MODULE` computes a module's numbers with Lean and
compares them with the files. Without Lean, `python3 scripts/precomputed.py check` compares every size and hash with
its file and prints `1699 modules, 0 with problems`.

### Axioms

After `lake build`, the first command prints the axioms of 25 declarations, the main theorems from level 4 up and
their library theorems, and the second those of the model problems. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`.

```sh
lake env lean scripts/PrintAxioms.lean
printf 'import PowerODE.Blowup\nimport Burgers.Blowup\nimport Heat.Blowup\nimport Stretching.Blowup\n#print axioms PowerODE.blowup\n#print axioms Burgers.gradient_blowup\n#print axioms Heat.blowup\n#print axioms Heat.lifespan_le\n#print axioms Stretching.blowup\n' | lake env lean --stdin
```

### Escape hatches

A proof could also cheat through compiled code or unchecked declarations. This search lists every use of the keywords
that allow it:

```sh
git grep -nwE 'implemented_by|extern|csimp|unsafe|partial def|opaque|native_decide|sorry|axiom|debug.skipKernelTC' -- '*.lean'
```

It finds 43 lines, and none of them can affect a theorem. (We search for `partial def` because `partial` alone
matches about 1,250 lines of comments on partial derivatives and partial sums.)

- 10 `sorry`s are the placeholder proofs of the statement files, which no module imports. 4 more are in comments.
- 2 `implemented_by` and 13 `csimp` attributes in `NavierStokes/Nonuniqueness/` change only compiled code, which
  computes certificate values before they are stored. The kernel never runs it, so a wrong value would fail a check.
- 3 `partial def`s in `Precomputed.lean` convert between bytes and numbers for `precomputed%` during elaboration.
- 4 `unsafe def`s and the string `"axiom"` are in `book/tooling/ExportNodes.lean`, a book script in no library.
- 5 `unsafe def`s and a `partial def` are in `tooling/graph/Export.lean`, a script in no library that exports the
  declaration graph for the analyses of [`tooling/graph`](tooling/graph/README.md).

There is no `extern`, `opaque`, `native_decide`, `axiom` declaration or `debug.skipKernelTC`, and a theorem that
depended on compiled code would show an extra axiom such as `Lean.ofReduceBool` in the axiom check.

### Comparator

[Comparator](https://github.com/leanprover/comparator) checks that a library module proves exactly the theorems of a
statement file, with the same definitions and the three axioms. In a fresh clone, with
[landrun](https://github.com/Zouuup/landrun) and [lean4export](https://github.com/leanprover/lean4export) on the path,

```sh
lake exe comparator ComparatorChallenges/NavierStokes.json
```

checks one challenge and replays its proofs in the kernel. On one thread the replay took 585 s for NavierStokes, 925 s
for AffineCore and 1,104 s for Euler, and on 23 October 2026 8,359 s for EulerBlowup and 12,452 s for the original
proof of BoussinesqBlowup ([reproducibility](docs/reproducibility.html)). Comparator has not been run since levels 5
to 7 were shortened; the BoussinesqBlowup challenge now replays the affine-core proof. The De Gregorio and
nonuniqueness proofs are too large to replay, so a patched Comparator
([ComparatorChallenges/README.md](ComparatorChallenges/README.md)) checks their statements, definitions and axioms,
and the default build checks their proofs in the kernel.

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

## What it builds on

- [Mathlib](https://github.com/leanprover-community/mathlib4) (The mathlib Community, "The Lean mathematical library",
  [CPP 2020](https://doi.org/10.1145/3372885.3373824)).
- [LeanPDE](https://github.com/Robertboy18/PDEAtlas): the partial-derivative calculus of every proof, the general
  theorems behind levels 0 to 3, and much of the De Gregorio, Navier–Stokes and nonuniqueness analysis.
- [SymLean](https://github.com/Robertboy18/SymLean), our computer algebra system: `cas` proves derivatives, integrals
  and identities, `cega` proves bounds on boxes, and its interval arithmetic carries the De Gregorio and
  nonuniqueness certificates.
- [FloatLib](https://github.com/lean-dojo/FloatLib), through SymLean: the certified enclosures behind the `cega`
  bounds and the binary64 format in which the De Gregorio proof replays the published profile.

## Credits

The Boussinesq, affine-core and forced Euler proofs come from Levent Alpöge and Tristan Buckmaster's
[fluid_lean](https://github.com/tristanbuckmaster/fluid_lean), the forced Navier–Stokes and unforced Euler proofs and
`Core/` from OpenAI's [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler), and the Navier–Stokes
and Euler challenge statements are adapted from Formal Conjectures. Thank you all for making your work open.

The De Gregorio and nonuniqueness proofs come from LeanPDE and start from data published by Chen, Hou and Huang and
by Hou, Wang and Yang, and I'm glad they did. The De Gregorio profile is the file `w8000.mat` of the MATLAB codes of
Chen, Hou and Huang; [provenance.json](DeGregorio/Profiles/provenance.json) records the files, their SHA-256 hashes
and how each value was read, and no license for them. The nonuniqueness data come from
[HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness), and
[NOTICE](NOTICE) records the commit and the terms under which they are included.

## License

The repository is distributed under the Apache License 2.0 ([LICENSE](LICENSE)), and [NOTICE](NOTICE) records where
each part comes from and who holds its copyright. Lean 4, Mathlib, LeanPDE, SymLean, Comparator and lean4export are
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
