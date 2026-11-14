---
number: 33
slug: reading-the-lean-proof
title: Reading the Lean proof
summary: How the formal proofs are laid out and how they are checked. One Lake package on Lean v4.35.0 and Mathlib v4.35.0 has seventeen default build targets: one for each of its fourteen proofs, two of them outside this book, one for the interval certificates that the forced Euler proof reads, one for shared lemmas and one for the challenge statements, and it lists the proofs as a ladder from u' = u^p to Navier–Stokes. Three more libraries, built on request, keep the original proofs of the planar Boussinesq theorem and of the steps of the OpenAI proofs that the default proofs replaced. Where LeanPDE enters, how a paper lemma becomes a declaration, one certificate of the original Boussinesq proof followed from its integers to the theorem, and the six constant certificates of the OpenAI proofs. How the Comparator matches each solution against its challenge by comparing elaborated terms, and why its term comparison fixes the order of the definitions in the library's copy of a statement. The last sections give the commands to build and to run the check, list what is trusted, and show how to find the Lean behind any lemma.
phases: [lean]
---

::: plain
Lean is a proof assistant: a programming language in which you can also write mathematics. A definition is written like a program, a theorem is written as a type, and a proof is a program of that type. A small core program, the {{c33.kernel}}, checks every proof step by step down to the axioms, so you do not have to read a proof to trust it. You do have to trust that the statement says what you mean, that the kernel is correct, and the axioms themselves. Every theorem in this book is proved in one Lean package, and a separate program, the Comparator, checks that each proof proves exactly the statement in its challenge file.
:::

The unit of the package is the {{c33.module}}, one Lean file, named by its path with dots for slashes. The file `BoussinesqBlowup/Outline.lean` is the module `BoussinesqBlowup.Outline`, and it holds [[BoussinesqBlowup.gradientBlowup_of_affineCore]]. A module lists the modules it needs in `import` lines at its top, and Lean checks it only after all of those. The package builds on Lean 4.35 [@lean4] and {{c33.mathlib}} [@mathlib], with LeanPDE [@leanpde] for reusable analytic lemmas and, through SymLean [@symlean], checked computer algebra and {{c33.interval}}. A green build checks every proof, and the Comparator checks that the final theorems state exactly what the challenge files state.

[What is proved](#/chapter/what-is-proved) quotes the five challenge files and sums up the Comparator. The rule the Comparator enforces reaches down to the order of definitions inside one file.

## One Lake package

::: plain
Lake, Lean's build tool, reads the package description from a Lean file. It pins the dependencies, selects how the numerical certificates are checked and assigns every source module to a build library. The package has seventeen default library targets: one for each of its fourteen proofs, which it lists as a ladder from the equation $u'=u^p$ to the Navier–Stokes equations, one for the interval certificates that the forced Euler proof reads, one for shared lemmas and one for the challenge statements. Three further libraries hold original proofs that the default proofs replaced, and Lake builds them only when asked. Lake checks each module after its imports and stops if a proof fails.
:::

The file that {{c33.lake}} reads is `lakefile.lean`. Its four direct dependencies are SymLean, LeanPDE, Mathlib and the Comparator. SymLean and LeanPDE follow their `main` branches, at the commits that `lake-manifest.json` records; Mathlib and the Comparator use the tag `v4.35.0`. The two certificate dependencies receive the same profile:

```lean
-- from lakefile
require SymLean from git "https://github.com/Robertboy18/SymLean.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require LeanPDE from git "https://github.com/Robertboy18/PDEAtlas.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode
```

`certificatesMode` selects `kernel` by default; `fast` and its alias `native` select compiled certificate evaluation and a separate build directory:

```lean
-- from lakefile
def certificatesMode : String :=
  match (get_config? certificates).getD "kernel" with
  | "kernel" => "kernel"
  | "fast" | "native" => "fast"
  | value => panic! s!"Unknown certificates profile '{value}'; use kernel or fast"

package BlowupZoo where
  version := v!"0.1.0"
  buildDir := if certificatesMode == "fast" then ".lake/build-fast" else ".lake/build"
```

The file `lean-toolchain` holds `leanprover/lean4:v4.35.0`, and `lake-manifest.json` records every dependency's exact revision, including lean4export and FloatLib, which comes in through SymLean. LeanPDE supplies the analytic interfaces and uses SymLean for checked computer algebra and interval certificates. [Building the proofs](#/chapter/reading-the-lean-proof/building-the-proofs) gives the profile commands.

Most files use Lean's module system: they start with `module` and mark with `public` the imports and declarations that other files see. The protected statement and Solution files are ordinary files, and a module cannot import an ordinary file, so their ordinary importers, directly or through other files, are ordinary too: 500 files of the default libraries, 468 of them in `NavierStokes` and 22 in `Euler`, and 136 files of the Original libraries, 135 of them in `NavierStokesOriginal`. The libraries that hold such files set `allowNonModules := true`, which only silences Lake's warning about an ordinary file that imports a module. `Core`, the seven libraries of levels 0 to 3.5 and 4.5, the Boussinesq certificates and `NavierStokesNonuniqueness` hold modules only and keep the default `false`. For example:

```lean
-- from lakefile
@[default_target] lean_lib AffineCore where
  roots := #[]
  globs := #[.submodules `AffineCore]
  allowNonModules := true
  leanOptions := standardOptions
```

Each file has exactly one owner. Every target sets `roots := #[]`, so Lake cannot also assign descendants through its default root rule, and most targets take the whole folder of their proof.

The lakefile lists the targets in the order of the ladder, from the ordinary differential equation of level 0 to the Navier–Stokes nonuniqueness of level 8, with one comment line for each level, and ends with the shared lemmas and the challenge statements. Level 0 is the smallest target:

```lean
-- from lakefile
-- Level 0: the ordinary differential equation `u' = u ^ p`.
@[default_target] lean_lib PowerODE where
  roots := #[]
  globs := #[.submodules `PowerODE]
  leanOptions := standardOptions
```

| Level | Lake target | Source modules | What it proves |
| ---: | --- | ---: | --- |
| 0 | `PowerODE` | 1 | the exact lifespan of $u'=u^p$ |
| 1 | `Burgers` | 2 | gradient blowup for Burgers' equation |
| 2 | `Heat` | 1 | blowup for $u_t-\Delta u=u^2$ on an interval and the bound on the lifespan |
| 2.5 | `Wave` | 1 | blowup for wave equations with a power source: bounds on the lifespan, and solutions that are unbounded near a finite time |
| 3 | `Stretching` | 1 | the explicit blowup of the vortex stretching model |
| 3.5 | `GeneralizedCLM` | 1 | the explicit blowup of the stretching model with half of the transport |
| 4 | `DeGregorio` | 665 | the De Gregorio blowup |
| 4.5 | `HouLuo` | 11 | blowup for the model of Luo and Hou on the circle: no global solution, and a bound on the lifespan |
| 5 | `AffineCore` | 1,118 | the forced Boussinesq blowup from the affine core |
| 5 | `BoussinesqBlowup` | 317 | the forced Boussinesq blowup, by rescaling the affine-core theorem, and the planar objects and estimates that `AffineCore` and `EulerBlowup` use |
| 5 | `BoussinesqBlowupCertificates` | 124 | the interval certificates of the dressed landing windows, which the forced Euler proof reads |
| 5 | `BoussinesqBlowupOriginal` | 961 | the original planar proof of the forced Boussinesq blowup, with its certificates; not a default target |
| 6 | `EulerBlowup` | 447 | the forced Euler blowup |
| 6 | `Euler` | 1,604 | the unforced Euler blowup |
| 6 | `EulerOriginal` | 246 | the original proofs of the steps of the unforced Euler blowup that the default proof replaced; not a default target |
| 7 | `NavierStokes` | 673 | the forced Navier–Stokes blowup |
| 7 | `NavierStokesOriginal` | 139 | the original proofs of the steps of the forced Navier–Stokes blowup that the default proof replaced; not a default target |
| 8 | `NavierStokesNonuniqueness` | 6,676 | the Navier–Stokes nonuniqueness |
| | `Core` | 11 | lemmas shared by the OpenAI proofs |
| | `ComparatorChallenges` | 8 | the challenge statements |

The certificate target has the one exception to the line-length linter:

```lean
-- from lakefile
@[default_target] lean_lib BoussinesqBlowupCertificates where
  roots := #[]
  globs := certificateFamilies.map (.submodules <| `BoussinesqBlowup.Num.Cert ++ ·)
  leanOptions := standardOptions.push ⟨`weak.linter.style.longLine, false⟩
```

`standardOptions` turns off implicit declaration of unknown variables, enables Mathlib's standard linters, limits files to 1,500 lines and treats warnings as errors. With `autoImplicit` left on, a misspelt variable in a signature could quietly become a new implicit argument and change the statement. The targets of the proof families followed here use these options. `BoussinesqBlowupCertificates` adds only the long-line exception, because its generator writes one table row or piece per line. `DeGregorio` and `NavierStokesNonuniqueness` receive the corresponding options and certificate profile through `certificateLibArgs`; `DeGregorio` also keeps the file-length limit. One `EulerBlowup/Evolution` file raises its own limit to 1,800 lines. The three Original libraries use `originalOptions`, which is `standardOptions` without the limit on the length of a line, because their modules are the modules of the original proofs with `Original` added to the names of the copied modules they import. Since {{c33.sorry}} is a warning, it fails those proof-library builds; the challenge files deliberately use it to state their theorems.

The library `BoussinesqBlowup` holds the statement of the planar theorem, its proof from the affine-core theorem, and the shared planar toolkit of its program. The interval certificates of the dressed landing windows, the two families `HB01234` and `SubBox0` below `BoussinesqBlowup/Num/Cert` that `certificateFamilies` names, form `BoussinesqBlowupCertificates`; they import the checker and the step table of `BoussinesqBlowup/Num`, and the modules `Num.Cert.DAll`, which collects them, and `Num.Cert.Final01` belong to `BoussinesqBlowup`. The module `BoussinesqBlowup.Main` defines the plane, the derivatives, the equations and the solution classes under the same names as the Boussinesq challenge file. `Cm24`, the modules of `BoussinesqBlowup/Analysis/` under the namespace `BoussinesqBlowup.Analysis`, is a small library of planar analysis inside it. It supplies the $C^j$ norm [[BoussinesqBlowup.Analysis.cnorm]] as a supremum over iterated partial derivatives, Taylor polynomials at the origin, the kernel of the Biot-Savart law with its cutoffs, polynomials transported by a flow up to a fixed order [[BoussinesqBlowup.Analysis.SolvesTrunc]], and estimates for layers that oscillate along such a phase. Apart from its calculus toolkit `BoussinesqBlowup.Analysis.Kit`, which also imports `BoussinesqBlowup.Basic`, it imports only Mathlib, LeanPDE and SymLean. The same directory holds the calculus of families of fields along a path, under the namespace `BoussinesqBlowup.Evolution`, which the proof uses. [The analysis underneath](#/chapter/the-analysis-underneath) uses it. `EulerBlowup` lifts the planar construction to an axisymmetric ring in three dimensions, and `AffineCore` proves the theorem from the explicit datum of [An exactly affine core](#/chapter/an-exactly-affine-core), from which `BoussinesqBlowup.Outline` derives the planar theorem. `BoussinesqBlowupOriginal` is the original planar proof of that theorem, in `BoussinesqBlowup/Original/`: the modules of the planar tower and its certificates that the default proof changed or deleted, and the modules that import them, under the same names with `Original` after the first component. `EulerOriginal` in `Euler/Original/` and `NavierStokesOriginal` in `NavierStokes/Original/` keep in the same way the original proofs of the steps that the default proofs of the OpenAI theorems replaced. Each Original library proves its theorems under the declaration names of the default library, so it cannot be imported together with the default modules it copies, and this book links only to declarations of the default libraries.

`Core` supplies generic calculus, integration and numerical lemmas to the OpenAI constructions. The Alpöge–Buckmaster forced Euler construction also uses its iterated-derivative estimates: `EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows` imports `Core.Calculus.IteratedDeriv`. The nonuniqueness root `NavierStokes/Nonuniqueness.lean` and its directory belong only to `NavierStokesNonuniqueness`. `ComparatorChallenges` holds eight statements, five for the theorems of this book and three for the libraries outside it, one Lean file each. Every challenge but `DeGregorioBlowupExtended` has a standard JSON configuration, and the three challenges outside the book have a statement-only configuration as well, the extended De Gregorio challenge only that one. `DeGregorio` proves the blowup of Chen, Hou and Huang for the De Gregorio model on the real line, and `NavierStokesNonuniqueness` the theorem of Hou, Wang and Yang that suitable Leray-Hopf solutions of the unforced Navier–Stokes equations are not unique. This book does not follow either proof; the module docs of `DeGregorio/Outline.lean` and `NavierStokes/Nonuniqueness.lean` outline them. `PowerODE`, `Burgers`, `Heat`, `Wave`, `Stretching`, `GeneralizedCLM` and `HouLuo` hold seven model problems, levels 0 to 3.5 and 4.5 of the ladder, from $u' = u^p$ to the model of Luo and Hou at a wall, with the main theorems of each level in one module whose module doc explains it; [The blowup ladder](#/chapter/the-blowup-ladder) follows them.

A glob `.submodules` selects every module below a name, `.andSubmodules` includes the named module as well, and `.one` selects that module alone. A bare `lake build` builds all seventeen default targets, and `lake build AffineCore`, or the name of any other target, builds that library with the modules it needs. The three Original libraries are built by name, as in `lake build BoussinesqBlowupOriginal`. `scripts/PrintAxioms.lean` stays outside every library.

The import figures below group files by proof family or directory. They count the certificates with `BoussinesqBlowup` and leave out the Original libraries.

## Who imports whom

::: plain
`Core` supplies shared calculus estimates. On the Alpöge–Buckmaster side the forced Euler proof and the affine core reuse the planar toolkit of `BoussinesqBlowup`, whose own theorem is derived from the affine core, and forced Euler also uses `Core`'s iterated-derivative bounds. The OpenAI Navier–Stokes and Euler proofs have separate construction trees that reuse the calculus, integration and numerical tools of `Core`. The challenge files use Mathlib alone.
:::

![Five boxes joined by arrows labelled 766, 108, 55, 54, 3 and 2, beside three histograms of modules by import depth.](assets/ch33-imports-alpoge-buckmaster.png "Left: the Alpöge–Buckmaster source families and the challenge files, without the original planar proof in BoussinesqBlowup/Original, with the certificates counted in BoussinesqBlowup and Cm24 drawn apart from the rest of it, each with its number of modules and of import lines that name a Mathlib module, and arrows labelled by the number of import lines from one source family into another. This five-group view omits the generic Core library, which the forced Euler construction also uses. Right: the number of modules at each import depth in the three Alpöge–Buckmaster proof families, with the Boussinesq certificate modules in light blue and the three Solution modules marked.")

[Figure 33.1](#/chapter/reading-the-lean-proof/figure-ch33-imports-alpoge-buckmaster) counts import lines between the source families. EulerBlowup has 447 modules and 766 import lines into BoussinesqBlowup, since the ring lift reuses the planar construction step by step. AffineCore has 1,118 modules and 108 import lines into BoussinesqBlowup, naming twenty-four Boussinesq modules. The most frequent targets are `BoussinesqBlowup.Main`, `BoussinesqBlowup.Hypotheses` and `BoussinesqBlowup.ReducedSystem.Prufer`, with twenty, nineteen and fifteen imports. Other imports bring in the ordinary differential equation kit from `Kit`, potential theory and the Bogovskii operator from `Lit`, the tools of the curl inversion from `CurlInversion`, and objects from `Layer` and `Uniqueness`. Three further imports enter Cm24: `AffineCore.Gauge.Framework.Ladder.Basic` imports `BoussinesqBlowup.Analysis.Basic`, and two stage-framework modules import `Analysis.CosineBound`. None is a certificate, as [Letters instead of numbers](#/chapter/letters-instead-of-numbers) leads one to expect. Two import lines go the other way: `BoussinesqBlowup.Outline` imports `AffineCore.Outline` and `AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited`, for the affine-core theorem and the cutoff of its admissible design.

The {{c33.importdepth}} of a module is 0 if it imports no module of the package, and otherwise one more than the largest depth among the package modules it imports. It is the length of the longest chain of imports below the module. `BoussinesqBlowup.Main` and `AffineCore.Statement.External` have depth 0. `BoussinesqBlowup.Solution` and `EulerBlowup.Solution` have depths 42 and 111, and `AffineCore.Solution` has depth 41.

In the Boussinesq panel the certificates still make the highest bars. One parameter module, `Num.Cert.SubBox0.DPreParams`, has depth 0, and the other certificates sit between depths 10 and 20, with 51 modules at depth 14. `Num.Cert.Final01` holds no certificate. It restates the theorem of the Outline and sits at depth 41, just under the Solution at depth 42. The other bars run from depth 0 to 69, with at most twenty modules at one depth. The 97 Boussinesq modules deeper than the Solution are stage machinery that only the forced Euler proof imports: of the 441 Boussinesq modules, 62 lie below `BoussinesqBlowup.Solution`, 58 below `AffineCore.Solution`, and 379 below `EulerBlowup.Solution` alone. Most AffineCore modules lie between depths 7 and 32; the largest bar has seventy-six modules at depth 12.

::: details The longest import chain under BoussinesqBlowup.Solution

Following a greatest-depth import at each step gives a chain of 43 modules and 42 imports from `BoussinesqBlowup.Solution` down to `BoussinesqBlowup.Main`. It runs through `Num.Cert.Final01` and `Outline` into `AffineCore.Outline`, and then through 37 more modules of AffineCore: `AffineCore.Gauge` with five modules of `Gauge/Proofs`, from `TheoremA.ThmAClosed` to `AngleGapLowStage`, then twenty-five modules of `Skeleton`, from `Framework.StageAux.RecoverSCompactFrameCapOfLetters` through the proofs of Lemma S and the leaves `R05` down to `Framework.ReadoutAt`, and six modules of `Design.Statement.Protocol`, from `Instance` to `Mat2`. It ends through `BoussinesqBlowup.Basic` at `BoussinesqBlowup.Main`. In the original library the chain under the Solution is the one of the planar tower, 83 modules long, through the designed solution, the time regularity of the force, the tower, Theorem H, the tower equation and the layer.

:::

On the OpenAI side, [Figure 33.2](#/chapter/reading-the-lean-proof/figure-ch33-imports-openai) counts direct imports from project modules and the longest project import chain below each module: 73 levels for the Navier–Stokes solution and 92 for Euler.

![Left: five boxes for NavierStokes, Euler, Core, LeanPDE with SymLean and FloatLib, and Mathlib, with arrows labelled by direct project import counts. Right: curves counting modules at each import depth for the NavierStokes, Euler and Core libraries, with the two solution modules marked by dashed lines.](assets/ch33-imports-openai.png "The import graph. Left: direct imports from project modules, without the libraries in Euler/Original and NavierStokes/Original. Imports internal to dependencies are not counted. The box of LeanPDE also counts SymLean and FloatLib: NavierStokes, Euler and Core have 90, 116 and 8 direct LeanPDE imports and 152, 187 and 1 direct SymLean imports, and Core imports FloatLib once. They import Mathlib 455, 873 and 26 times. NavierStokes and Euler import Core 36 and 11 times, and the eight challenge files import only Mathlib. Right: number of modules at each project import depth. Dashed lines mark NavierStokes.Comparator.Solution and Euler.Comparator.Solution.")

Most of what the constructions use is standard analysis from Mathlib. The counts do not show LeanPDE's own imports or the {{c33.floatlib}} [@floatlib] modules that come in through SymLean. The largest group in the Euler bump around depth 20 to 30 is general analysis under `Euler/Analysis/`. Above depth 60, most Euler modules are under `Euler/Construction/` (91 modules) or `Euler/Packets/` (42 modules); thirty-six of those construction modules are parent flows under `Euler/Construction/Parent/`. The longest chain climbs from the analysis through the correction and packet files and the stages of the construction to the finite lifespan and the gradient blowup of `Euler/Breakdown/`, and from there through `Euler/Comparator/Maximal/` to the solution module.

## What each directory holds

::: plain
Directories follow the proofs. The Boussinesq directory is cut by the steps of the planar construction, with the certificates and their checker in the step `Num`. In the default library fewer than one module in three is a certificate, and in the original planar proof more than two in three. The ring lift and the affine core are cut by the steps of their proofs too, the affine core with its background apart. The OpenAI libraries follow the steps of the papers.
:::

![Five bars, one per library and one for the original planar proof, split by directory. The bar of the original proof is mostly certificates.](assets/ch33-sizes.png "The number of modules in each Alpöge–Buckmaster library, split into its directories, with the certificates counted in BoussinesqBlowup and the original planar proof in BoussinesqBlowup/Original as a bar of its own, with the same split. The Boussinesq certificates Num.Cert are kept apart from the checker, the rest of Num. The directories of the nine other steps, ReducedSystem to SolutionConstruction, are grouped, as are the background directories CurlInversion, Fan, Frame and Hypotheses. Analysis holds Cm24 and the calculus of families of fields along a path. In EulerBlowup the steps Geometry to SolutionConstruction are grouped and Ring3D is drawn apart. In AffineCore the six step directories, Design to Assembly, are counted without the module beside each, and Framework holds the background. Top level counts the files directly inside the library's directory, in BoussinesqBlowup the Outline among them, and in AffineCore also the three files of Statement and Proofs.")

[Figure 33.3](#/chapter/reading-the-lean-proof/figure-ch33-sizes) measures the Alpöge–Buckmaster libraries in modules. The default library in the directory `BoussinesqBlowup` holds 441, and 126 of them are certificates in `Num/Cert`. The checker that reads them is 29 modules in `Num`. The directories of the nine other steps hold 212 modules, the background directories `CurlInversion`, `Fan`, `Frame` and `Hypotheses` 6, `Lit` 27 and `Kit` 9, and `Analysis` holds the 16 modules of Cm24 and 7 of the calculus of families of fields along a path. The original planar proof in `BoussinesqBlowup/Original` holds 961 modules: 663 certificates, 31 modules of the checker, 230 in the nine other steps, 5 in the background directories, 12 in `Lit`, 6 in `Kit` and 8 in `Analysis`. Its solution module also imports 42 planar modules of the default library, which the original proof uses unchanged.

| Directory | What it holds |
|---|---|
| `BoussinesqBlowup/Main.lean` | the statement vocabulary, identical to the challenge's, and `GradientBlowup` |
| `BoussinesqBlowup/Rescaling.lean` | the body `GradientBlowupAt κ` of the statement for one buoyancy constant, and the rescaling of the buoyancy constant |
| `BoussinesqBlowup/Outline.lean` | the proof of `GradientBlowup`: the body at $\kappa=1$ from the affine-core theorem, then every $\kappa$ by rescaling |
| `BoussinesqBlowup/ReducedSystem`, `Num`, `Layer`, `TowerData`, `TowerEstimates`, `Evolution`, `StageStep`, `Tower`, `Uniqueness`, `SolutionConstruction` | the ten steps of the planar construction in order, each with the part that the affine-core proof or the forced Euler proof uses: the stage equation with its runs and the dressed window bounds, the certificates of those windows, one layer with its profiles, recipe, kinematics and time rates, the record of a tower with its schedule and thresholds, the analytic rows, the parts of the tower equation, of the stage step, of the gluing of stages and of the time regularity of the force that the ring tower shares with the plane, and uniqueness in the Lipschitz class |
| `BoussinesqBlowup/CurlInversion`, `Fan`, `Frame`, `Hypotheses` | background: the tools for inverting the curl with compact support in `CurlInversion`, the gap equation in `Fan`, the quarter turn in `Frame` and the literature propositions in `Hypotheses` |
| `BoussinesqBlowup/Lit` | standard analysis proved from Mathlib, LeanPDE and SymLean: Newtonian potential, potential theory, Bogovskii, Calderón-Zygmund, Schauder, Sobolev embedding, Weyl |
| `BoussinesqBlowup/Kit` | tools: bootstrap, ordinary differential equations, linear propagators, convolution with parameters, Volterra |
| `BoussinesqBlowup/Num` | the checker: intervals, expressions, tubes, the table of the smooth step, the rows of the dressed windows |
| `BoussinesqBlowup/Analysis` | Cm24: the $C^j$ norm, Taylor polynomials, transported polynomials, oscillating bands and seed profiles; and the calculus of families of fields along a path |
| `BoussinesqBlowup/Num/Cert` | the certificates of the dressed windows on the first cell, in the families `SubBox0` and `HB01234` |
| `BoussinesqBlowup/Original` | the library `BoussinesqBlowupOriginal`, the original planar proof of `GradientBlowup`, in the same directories: the tower with Theorem R, Theorem H and Theorem K, the force and the readouts of the designed solution, the undressed and dressed windows on all eight cells with the certificate families `SubBox0` to `SubBox7`, `HB01234`, `HB567`, `HS123`, `HS45`, `HS67` and `OT3H`, and the theorem `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` in `Original/Solution.lean` |
| `EulerBlowup/Ring.lean` | the Euler vocabulary, identical to the challenge's, plus four ring definitions |
| `EulerBlowup/Outline.lean` | the place to start: the ring theorem proved from the results of the steps, with the steps in import order |
| `EulerBlowup/Geometry`, `Steering` | the ring, its lift and the statement, the force ledger, and the steering flow |
| `EulerBlowup/Layer`, `TowerData`, `TowerEstimates`, `Evolution`, `StageStep`, `Tower`, `SolutionConstruction` | the ring tower, in steps named after their planar twins: one stage, the tower and its step, the older layers during a stage, the local step, the stage family and its selection, the whole tower, and the design |
| `EulerBlowup/Ring3D` | the lift to three dimensions: velocity, force, pressure, readout, uniqueness and scaling |
| `AffineCore/Outline.lean` | the place to start: the proof told along its six steps, and the affine-core theorem with its internal staircase proved from the closing results of the steps |
| `AffineCore/Design.lean`, `AffineCore/Design` | the definitions in which the steps are stated, among them the stage protocol, the design letters, the schedule, the profiles and the initial datum, and the choice of a design with the bounds of its profiles |
| `AffineCore/Skeleton.lean`, `AffineCore/Skeleton` | Lemma S: the stage protocol runs without defaults for small $\varepsilon$ and large $N_1$, and its readout has the facts that the later steps use |
| `AffineCore/Gauge.lean`, `AffineCore/Gauge` | Theorem A: the time derivatives of the skeleton bounded in the gauge $\Pi_m$, with the ladders and the letters of the bounds |
| `AffineCore/Cascade.lean`, `AffineCore/Cascade` | the layers and the cascade lemma: each layer exact on the core with forces at most $N_m^{-1/2}$, the structure of its levels and the choice of the derivative counts |
| `AffineCore/Interface.lean`, `AffineCore/Interface` | the hypotheses of the cascade from the bounds of the gauge step for large $N_1$, and the choice of $N_1$ and of the derivative counts |
| `AffineCore/Assembly.lean`, `AffineCore/Assembly` | the solution assembled from the base flow and the layers, with its data, class, forces, blowup and uniqueness |
| `AffineCore/Framework` | the background: ordinary differential equations, with their definitions in `Statement/Protocol/ODEDefs.lean`, numerics, and mixed derivatives in space and time |
| `AffineCore/Statement/External.lean`, `AffineCore/Proofs/External` | the affine-core theorem in the vocabulary of the challenge, and its proof from the library's |
| `Core/Numerics/CertifiedBounds.lean` | the six constant certificates of the OpenAI proofs |
| `NavierStokes/Outline.lean` | the place to start: the proof told along the steps of §3 of the paper, and Theorem 1.1, with the flow at rest for $\lvert t\rvert\le 3/8$, proved from the results of the steps |
| `NavierStokes/Profiles.lean`, `NavierStokes/Profiles` | §4, Appendices A to C and Theorem 4.6: the leading profile, joined from an outer and an inner profile, with its stress in the admissible cone on the active annulus |
| `NavierStokes/Base.lean`, `NavierStokes/Base` | §5 and Proposition 5.5: the base flow, the profile corrected to every order near the axis and summed with cutoffs |
| `NavierStokes/Torus.lean`, `NavierStokes/Torus` | §6 and Lemma 6.1: the dyadic charts, slow cutoffs and rectangles, the common torus that separates overlapping labels, and the harmonic coefficient operators |
| `NavierStokes/Waves.lean`, `NavierStokes/Waves` | §7 and Proposition 7.5: the phases, the pulse equation, and the waves whose averaged products produce the leading stress |
| `NavierStokes/Mean.lean`, `NavierStokes/Mean` | §8 and Lemma 8.7: the compactly supported mean corrections, the pressure reconstruction and the five-row repair of the moment constraints |
| `NavierStokes/Iteration.lean`, `NavierStokes/Iteration` | §9 and Proposition 9.9: the correction cycle in general form, its uniform and diagonal estimates, the endpoint extensions and the assembly of the local field |
| `NavierStokes/Actual.lean`, `NavierStokes/Actual` | §9.3 and Propositions 9.5 and 9.6: the correction cycle run with the selected parameters and the concrete waves and mean corrections, and the selected local field |
| `NavierStokes/Local.lean`, `NavierStokes/Local` | §3 and Theorem 3.1: the local theorem, with all its conclusions for one choice of fields |
| `NavierStokes/R3.lean`, `NavierStokes/R3` | §10.1 to §10.4: the localized fields, the force with compact support in positive time, the energy bounds, the exclusion of a global solution (Lemma 10.5) and the viscosity rescaling (10.22) |
| `NavierStokes/Periodic` | §10.5 and Corollary 10.6: the construction periodized to the torus |
| `NavierStokes/Analysis` | the background: smooth extensions, flat primitives, parameter dependence, moment repair, periodic integration, Volterra estimates, and the tangent projection of (7.6) with the existence on finite intervals used for Proposition 7.2 |
| `NavierStokes/ProblemStatement.lean` | the space-time types, the differential operators and the properties of a periodic flow at viscosity one that blows up at time one |
| `NavierStokes/Comparator` | the solution classes in `Definitions.lean` and the final theorems in `Solution.lean` |
| `Euler/Outline.lean` | the place to start: the proof told along the five stages of §2.3 of the paper, and Theorem 1.1 for the constructed datum, proved from the results of the steps |
| `Euler/Packets.lean`, `Euler/Packets` | §3 and Proposition 3.1: one wave packet over a parent flow, its expansion (§3.1, §3.2, §3.5), its exact solution, Claims 1 and 2 (§3.7, §3.8) and the bounds and supports of Claim 3 (§3.9) |
| `Euler/Mean.lean`, `Euler/Mean` | §3.3 and Lemma 3.2(a), the mean inverse |
| `Euler/Transverse.lean`, `Euler/Transverse` | §3.4 and Lemma 3.2(b), the transverse inverse |
| `Euler/Correction.lean`, `Euler/Correction` | §3.6 and Lemma 3.3, the correction that makes the packet an exact solution |
| `Euler/Amplification.lean`, `Euler/Amplification` | §4 and Proposition 4.1, one module per section: `Statement` and `Guards` for §4.1, then `Activation`, `Frame`, `Growth`, `Stability` and `NextFrame` for §4.2 to §4.6 |
| `Euler/Construction.lean`, `Euler/Construction` | §5: the base flow and the first packet in `Base` (§5.1, §5.6), the scales in `Scales` (§5.2, §5.3, §5.5), the stage invariant and the inductive step in `Stage` (§5.4, §5.7), the parent of a stage and the choice of its packet in `Parent`, the zero-angle slice of an exact packet in `Physical`, and the local solution of a static datum in `Static` |
| `Euler/Breakdown.lean`, `Euler/Breakdown` | §6: the limiting datum and the failure of an evolution on the base horizon in `Limit` (§6.1, §6.2), the finite lifespan in `Breakdown.lean` and `FiniteLifespan`, and the gradient blowup of §6.3 in `C1Breakdown` and `C1Limsup` |
| `Euler/Analysis` | the background: the norms of §2.4, the cutoffs and factorial estimates of §3.1, calculus on the cylinder $\mathbb R^3\times\mathbb T$, Sobolev and Gevrey estimates, transport, pressure, energy, heat kernels and mollifiers |
| `Euler/LocalTheory` | smooth Euler flows on $\mathbb R^3$: local existence (§5.1), $H^3$ stability (§6.2), and continuation by the criterion of Beale, Kato and Majda (§6.3) |
| `Euler/Comparator` | the solution classes in `Definitions.lean` and the final theorems in `Solution.lean`, with the transfer between them in `Bridge`, `Recovery`, `Truncation` and `Maximal` |
| `Euler/Compactness`, `Vorticity`, `Scaling` | the tools of the transfer: transport and confinement of vorticity, the compact vorticity argument that excludes a global solution, and the rescaling of Euler solutions |
| `Euler/Original` | the library `EulerOriginal`, the original proofs of three steps that the default proof replaced: the viscous correction of Lemma 3.3 by heat maximal regularity, the three scalar arguments of §4.4 and §4.5, and Lemma 3.2 with the forms that contain the pressure Hessian |
| `NavierStokes/Original` | the library `NavierStokesOriginal`, the original proofs of two steps that the default proof replaced: the exponential tilt of Lemma C.1, and the chart comparison of the whole correction state of §9 |
| `DeGregorio`, `NavierStokes/Nonuniqueness` | the two proof families outside this book |

The certificate families are the parts of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel). In the original library `SubBox0` to `SubBox7` are the eight sub-boxes of starting points, the `HB` and `HS` families the dressed over-tilt tubes for the Big and Small boxes, and `OT3H` the undressed over-tilt tubes. The default library keeps `SubBox0`, with the dressed certificates of the first sub-box, and `HB01234`, the Big over-tilt tubes that it reads.

The module docs of the files `Outline.lean` of `NavierStokes`, `Euler`, `BoussinesqBlowup`, `EulerBlowup` and `AffineCore` list every directory of their libraries.

In `Euler` each step of the proof is a module beside a directory of the same name, such as `Euler/Amplification.lean` beside `Euler/Amplification/`. The module states the main result of the step, and its doc says where the step sits in the paper and what the directory holds. Reading starts at `Euler/Outline.lean`. Its module doc tells the proof stage by stage and names the main declaration of each step, and [[EulerPacketInduction.initialDatum_blowup]] there proves Theorem 1.1 for the constructed datum from these declarations: the datum is smooth, compactly supported, divergence free and nonzero, its maximal lifespan satisfies $0<T^*\le1$, smooth solutions exist on $[0,T]$ exactly for $0<T<T^*$, and both the upper limit of $\|\nabla u(t)\|_\infty$ as $t\uparrow T^*$ and the integral of $\|\operatorname{curl}u(t)\|_\infty$ over $[0,T^*)$ are infinite.

`NavierStokes` is laid out in the same way, with the steps in the order of §3 of the paper, such as `NavierStokes/Waves.lean` beside `NavierStokes/Waves/`. Reading starts at `NavierStokes/Outline.lean`. Its module doc tells the proof step by step and names the main declaration of each step, and [[NavierStokesR3.theorem_1_1_with_initial_rest]] there proves Theorem 1.1 from these declarations: for every viscosity $\nu>0$ there are a smooth force with compact support in space and in positive time, and a velocity and a pressure supported in a fixed compact set that solve the forced Navier–Stokes equations on $\mathbb R^3\times[0,1)$ from zero initial velocity, with bounded energy on $[0,1)$, unbounded speed as $t\uparrow1$ and the flow at rest for $|t|\le 3/8$, and no global smooth solution with the same force and zero datum has bounded energy.

`BoussinesqBlowup` has ten step directories, from the reduced system to the solution, such as `BoussinesqBlowup/StageStep/`, and the background toolkits beside them. They hold the planar objects and estimates that the affine-core proof and the forced Euler proof use. Reading starts at `BoussinesqBlowup/Outline.lean`. Its module doc says how the theorem is proved and lists every directory, and [[BoussinesqBlowup.gradientBlowup_of_affineCore]] there proves `GradientBlowup` in two steps: [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]] takes the affine-core theorem at the amplitude $A_0=1$ and the cutoff of an admissible design and keeps the clauses of the planar statement at $\kappa=1$, and [[BoussinesqBlowup.boussinesq_rescale]] in `BoussinesqBlowup/Rescaling.lean` carries them to every $\kappa>0$. The original planar proof is read from `BoussinesqBlowup/Original/Outline.lean`. A step of it has no module of its own name: the module that proves its closing result, such as `BoussinesqBlowup/Original/StageStep/TheoremH/Statement.lean` for Theorem H, also describes the whole step, and `BoussinesqBlowup.gradientBlowup_of_windows` in that Outline proves `GradientBlowup` from the main declarations of the steps, under the four hypotheses that the next section names.

`AffineCore`, like `Euler`, has a module beside each step directory, such as `AffineCore/Gauge.lean` beside `AffineCore/Gauge/`, and inside a step directory the modules are cut by role, into `Statement`, `Construction`, `Framework`, `Leaves` and `Proofs` as far as the step has them. Reading starts at `AffineCore/Outline.lean`. Its module doc tells the proof step by step and names the main declarations of each step, and [[AffineCore.StaircaseBlowupStatement.proof]] there proves the affine-core theorem with its internal staircase from the closing results of the steps: for every amplitude $A_0\ge1$ and every radial cutoff $\chi_0$ there are a finite time $T$ and a classical solution of the forced Boussinesq system on $[0,T)$ from the temperature `thetaIn A₀ χ₀` and the fluid at rest, with smooth forces, whose temperature, vorticity and forces vanish outside a fixed ball, whose temperature gradient becomes unbounded as $t\uparrow T$ while the temperature stays bounded, and which is unique among solutions of the Lipschitz class with the same forces and data.

## Names that look alike

::: plain
The source has several families of nearly equal names. A handful of rules decode them: which name carries hypotheses and which carries none, which is a proposition and which its proof, and how decimals are written in a module name.
:::

The Boussinesq theorem has three names in the default library. [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]] is the body of the statement at $\kappa=1$, [[BoussinesqBlowup.gradientBlowup_of_affineCore]] is the statement for every $\kappa>0$, and [[BoussinesqBlowup.Num.Cert.gradientBlowup]] is the same theorem under the name that the solution module reads. The module `BoussinesqBlowup.Outline` holds the first two and `BoussinesqBlowup.Num.Cert.Final01` the last, which keeps the name of a certificate module although no certificate enters it. In the original library the theorem has five names, in `BoussinesqBlowup/Original/Outline.lean` and `BoussinesqBlowup/Original/Num/Cert/Final01.lean`. `BoussinesqBlowup.gradientBlowup_of_windows` takes four hypotheses: a Bogovskii operator on annuli, the potential theory of the plane, and two kinds of windows. `BoussinesqBlowup.theorem01'` discharges the first two with theorems of `Lit` and keeps the windows. `BoussinesqBlowup.theorem01''` takes the windows in their ordinary differential equation form. `BoussinesqBlowup.Num.gradientBlowup_of_certs` takes certificates instead, and the original `BoussinesqBlowup.Num.Cert.gradientBlowup` feeds it the certificates and has no hypotheses left. The primes have nothing to do with Euler.

The Euler theorem is `theorem01prime`, also twice. [[EulerBlowup.Ring3D.theorem01prime]] takes the dressed landing windows as a hypothesis, and [[EulerBlowup.Num.Cert.theorem01prime]] supplies them from the certificates of the dressed windows under `BoussinesqBlowup/Num/Cert`. Both prove [[EulerBlowup.Ring.Theorem01primeStatement']]. It is the shorter [[EulerBlowup.Theorem01primeStatement]] of `Ring.lean` with more clauses. Among them, the swirl and the vorticity vanish at all times outside a torus of tube radius just over $r_0/4$ around the circle of radius $r_0$, the force vanishes outside a wider torus, and the points where the gradients grow lie in the first one. Inside, [[EulerBlowup.Ring3D.RingDesignExists]] is a proposition, a design for every ring radius $r_0\ge4$, and [[EulerBlowup.Ring.SolutionConstruction.ringDesignExists]], one capital letter away, is its proof from the windows.

Some names have twins by design. [[ChainPlanar.curl2]] is the curl of the AffineCore challenge vocabulary, and [[BoussinesqBlowup.curl2]] is the library's. They have the same definition, so the kernel accepts a statement about one as a statement about the other, and the AffineCore proof passes between them without a lemma.

The analytic declarations are named for what they prove. [[BoussinesqBlowup.Layer.AmpKin.propagator_growth_le]] in `Layer/Propagator.lean` bounds the amplitude propagator of a layer by the growth of the layer, [[BoussinesqBlowup.Layer.cnorm_good_forces_le]] in `Layer/Force/Total.lean` bounds the forces of the pieces of a layer by $N^{-1/2}$, and [[BoussinesqBlowup.Layer.exists_stageOutput]] in `Layer/Stage/StageProposition.lean` gives the stage output of one layer. Some AffineCore module names are short codes. `AffineCore.Skeleton.Proofs.LemmaS.Lem415C1` holds the proof of [[AffineCore.LemmaS.ReducedRampVorticityLowerStatement]], a lower bound on the quantity $W$ of the steering model. Helpers carry the suffix `_aux` or live in a namespace ending in `.aux`. The leaf modules `AffineCore/Skeleton/Leaves/R05*.lean`, for Lemma S, and `AffineCore/Gauge/Leaves/R06.lean`, for the induction that raises the ladder bounds of Theorem A one order at a time, are named after the rounds in which the proofs were once grouped.

Certificate modules write a decimal point as `p` inside a number. In the original library, under `BoussinesqBlowup/Original/Num/Cert/`, `HS123/DS3_land_1p5199742_1p53.lean` covers hump lengths from $1.5199742$ to $1.53$, and `OT3H/OT3_l153.lean` is the chunk that starts at $D=1.53$. A trailing `_p0`, `_p1` and so on numbers the files a list of pieces is spread over, so the 6 pieces of that chunk sit in `OT3_l153_p0`, `OT3_l153_p1` and `OT3_l153_p2`, one in the first file, three in the second and two in the third.

## Where LeanPDE enters

::: plain
Some steps of a PDE proof recur in many arguments: an energy that starts at zero stays zero, or an explicit formula has a particular derivative. LeanPDE supplies reusable proofs for both kinds of step, the second through SymLean, which it brings along. The calling proof still has to establish the hypotheses. The computer algebra tactic of SymLean, `cas`, constructs a proof of the stated identity or derivative, which Lean checks with the rest of the declaration.
:::

The torus uniqueness argument of [Chapter 27](#/chapter/whole-space-and-torus-breakdown) is a direct example. The local theorem [[NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc]] derives an inequality for the difference energy $E(t)=\int_{[0,1]^3}|u-v|^2$. Smoothness and periodic integration give continuity on $[a,b]$, nonnegativity, differentiability for $a<t<b$, and $E'(t)\le 2B E(t)$ for a bound $B$ on the spatial derivative of $u$, and equal initial data give $E(a)=0$. It then calls `PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul`, from `PDE.Analysis.Evolution.Time.GronwallInterior`, to conclude $E(t)=0$ throughout $[a,b]$. At the endpoints only continuity is required.

The same interior Gronwall API handles energies with an additive error through `PDE.Analysis.Evolution.le_gronwallBound_of_deriv_le_interior`:

| Local consumer | Hypotheses and resulting bound |
| --- | --- |
| [[NavierStokesR3.ComparisonGronwall.exp_neg_mul_le_of_deriv_le]] | For $a\le b$, $K,\varepsilon\ge0$, $E(a)\le0$ and $E'\le KE+\varepsilon$, apply Gronwall to $e^{-K(t-a)}E(t)$ to obtain $e^{-K(t-a)}E(t)\le\varepsilon(t-a)$. |
| [[NavierStokesR3.ScalarEnergyBound.forced_gronwall]] | For $T\ge0$, $E(0)=0$ and $E'\le E+C$, the API gives $E(t)\le C(e^t-1)$ on $[0,T]$. |
| [[Euler.SquaredMetricStability.linear_growth_bound]] | For $A,B,T\ge0$, $E(0)\le0$ and $E'\le AE+B$, apply the API to $F(t)=E(t)+B(T-t)$. Since $E\le F$ and $F'\le AF$, the result is $E(t)\le BT e^{AT}$. |

For functions on a compact space $X$, [[ContinuousLinearMap.compLeftContinuous₂]] transports LeanPDE's bounded-function bilinear lift to the pointwise operation $(f,g)\mapsto(x\mapsto L(f(x),g(x)))$, and [[ContinuousLinearMap.norm_compLeftContinuous₂_le]] keeps the bound $\|L_{\rm lifted}\|\le\|L\|$.

In the Euler particle map, [[Euler.DeformationVolume.determinant_hasDerivAt]] starts with the entrywise equation $F'=MF$. LeanPDE's `PDE.Analysis.Matrix.hasFDerivAt_det` and `PDE.Analysis.Matrix.detDerivative_apply` provide the determinant derivative, and the adjugate identity gives

$$
\frac{d}{dt}\det F=\operatorname{tr}(M)\det F.
$$

No invertibility hypothesis on $F$ is needed. Trace-free evolution and an initial determinant of one then preserve the determinant, which feeds the change-of-variables theorem [[Euler.DeformationVolume.measurePreserving_of_det_one]].

For the Navier–Stokes tangent equation, [[NavierStokes.TangentODE.IntervalSystem.exists_contracting_iterate]] applies `PDE.Analysis.ODE.exists_contractingWith_iterate_volterra`. On a compact ordered time interval, for a continuous field with one global Lipschitz constant in the state variable and integrability along continuous curves, it shows that some iterate of the Picard map $P(f)(t)=x_0+\int_a^t F(s,f(s))\,ds$ is a contraction.

Integration is another shared piece of analysis. A profile history has the form

$$
H(p)=\int_0^1 G(p,\theta)\,d\theta,
$$

where $p$ carries the profile parameters. [[NavierStokes.ProfileHistories.compact_parameter_integral_hasFDerivAt]] applies `PDE.Calculus.hasFDerivAt_intervalAverage_of_joint` under joint smoothness along $s\times[0,1]$, for an open parameter set $s$. The companion [[NavierStokes.ProfileHistories.compact_parameter_integral_smooth]] applies `PDE.Calculus.contDiffAt_intervalAverage_of_joint` at each finite order.

[[NavierStokes.TailEnergyBounds.postPulseEnergy_hasDerivAt]] splits the outgoing energy at the end of the flattening interval, so only a compact interval needs differentiation. It and [[NavierStokes.ResetEnergyBounds.resetEnergy_hasDerivAt]], for a smooth coefficient family `c : ℝ → Coeff`, use `PDE.Analysis.hasFDerivAt_intervalIntegral_of_contDiff`, and their smoothness proofs use `PDE.Analysis.contDiff_intervalIntegral`. For the whole-space energy argument, [[NavierStokesR3.CompactTimeIntegral.hasDerivAt_integral_of_contDiffOn_of_hasDerivAt]] uses `hasDerivAt_integral_of_locally_uniform_compact_support` from `PDE.Analysis.Calculus.ParametricIntegral.CompactSupport`. There the integrands share a compact spatial support throughout $[a,b]$, and the local theorem assumes joint $C^1$ regularity on $[a,b]\times\mathbb R^3$ and a pointwise time derivative at $a<t<b$.

Euler also uses LeanPDE's integral form of Gronwall. For $a\le b$, [[Euler.PacketPerturbation.integral_absorb]] starts from an inequality holding for every $t\in[a,b]$:

$$
g(t)\le A+K\int_a^t g(s)\,ds,\qquad K(b-a)\le\tfrac12.
$$

Continuity and $K\ge0$ allow `PDE.Analysis.Evolution.le_mul_exp_of_le_const_add_mul_intervalIntegral` to give $g(t)\le A e^{K(t-a)}$. Nonnegativity of $g$ and the inequality at $a$ give $A\ge0$. CEGA then certifies $e^x\le2$ for $0\le x\le1/2$, which gives $g(t)\le2A$.

Explicit calculus uses a different interface. The files import `CAS.ExactTactic` for `cas`, or `CAS.IntegrationTactic` when `cas` evaluates an integral, and the goals use Mathlib's `HasDerivAt` and integral notation. For example, the flat primitive in Appendix A uses the coordinate $x/\sqrt{1+x^2t}$, and [[NavierStokes.FlatKernelBounds.hasDerivAt_coordinate]] reads:

```lean
-- from NavierStokes.Analysis.Flat.KernelBounds
theorem hasDerivAt_coordinate {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ coordinate y t) ((denominator x t)⁻¹ ^ 3) x := by
  unfold coordinate denominator
  cas
```

Here `denominator x t` is $\sqrt{1+x^2t}$. The hypothesis $t\ge0$ makes $1+x^2t\ge1$, and CAS proves the derivative and simplifies it to $(\sqrt{1+x^2t})^{-3}$.

The outgoing tail uses an improper integral in [[NavierStokes.TailEnergyBounds.integral_shift_exp]]:

```lean
-- from NavierStokes.Profiles.Outgoing.Tail.EnergyBounds
theorem integral_shift_exp {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (∫ y in Ioi R, Real.exp (-a * (y - R))) = 1 / a := by
  simp_rw [mul_sub]
  cas using ha
```

The positivity of $a$ supplies decay at infinity. Other uses show where the calculation ends and the surrounding analysis resumes:

| Local declaration | What the proof supplies and CAS checks |
| --- | --- |
| [[NavierStokes.RadialHeatProfile.kernel_hasDerivAt_z]] | With $z\ge0$ and $v>0$, the base $1+zv$ is positive, and `cas` proves the derivative in $z$. Integrability of the kernel is a separate analytic lemma. |
| [[NavierStokes.PulseAmplitude.weightedSquare_integral]] | The proof supplies `weightedSquarePrimitive a`, an explicit antiderivative of $e^{-2z}(z-a)^2$, to `cas [integrate primitive := weightedSquarePrimitive a]`. The tactic checks that primitive and evaluates the oriented integral from $l$ to $u$. |
| [[NavierStokes.PhaseCalculus.backwardMaterialOp_phase]] | After the Fréchet derivative of the slow coefficients is substituted into the material operator, `cas` closes the scalar algebra giving the transport defect. |
| [[Euler.PeriodicProfile.profile_hasDerivAt]] | Positivity of $1+\delta-\cos t$, proved from $\delta>0$, supports the quotient derivative inside the arctangent profile of [Chapter 28](#/chapter/how-euler-amplifies). |

## How a paper lemma becomes a declaration

::: plain
A paper can say that a quantity is bounded below by some positive constant. Here the Lean proof chooses the explicit constant 0.6257391613 for the factor by which an initial slope speeds up the solution of an ODE. The proof compares two solutions in a normal form of the equation, reduces the bound to one inequality between explicit numbers, and hands that inequality to a separate certificate.
:::

Section 4.5 of the Euler paper solves the transverse equation $(D\,Y')'=c\,Y$ with the reduction of order formula (4.26),

$$
V_\lambda=V_0\,(1+\lambda I),\qquad I(\tau)=\int_0^\tau\frac{du}{D(u)\,V_0(u)^2},\qquad I(1)\ge c>0,
$$

and justifies the last bound by "uniformly bounded ideal coefficients on $0\le\tau\le 1$". The slope $\lambda$ of the new solution multiplies $I$, so a lower bound on $I(1)$ is what turns an initial slope into growth after scaled time one: for $c\le1$ it gives $V_\lambda\ge c\,(1+\lambda)\,V_0$ for $\tau\ge1$. The formalization states this consequence, with a rational value of $c$ that can be carried into later estimates. In the scaled variables of [Chapter 30](#/chapter/amplification-and-transfer) the diffusion coefficient is $D(s)=1+\varepsilon^4 s^4$. The zero slope solution $F$ solves $(D\,F')'=2(1-\varepsilon^4s^2)\,F$ with $F(0)=1$, $F'(0)=0$, and $Z$ solves the same equation with $Z(0)=1$, $Z'(0)=\lambda$. The Lean statement fixes $c=0.6257391613$:

```lean
-- from Euler.Amplification.Growth.NormalForm
theorem scalarODE_slope_uniform_lower_rational {lam : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hlam : 0 ≤ lam) (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam) :
    ∀ t, 1 ≤ t → ((6257391613 / 10000000000) * (1 + lam)) * F t ≤ Z t := by
```

The two solutions and their equations are variables of the section that holds the theorem:

```lean
-- from Euler.Amplification.Growth.NormalForm
variable {ε : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
  (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
  (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
  (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * F₁ s)
    (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * F t) t)
  (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
    (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
```

The hypotheses are the ODE written as derivative statements: `F₁` is the derivative of `F`, the flux $D\,F_1$ has derivative $2(1-\varepsilon^4t^2)F$, and the same holds for `Z`. This is how most of the formalization handles differential equations. Instead of a solution operator, a lemma takes the function and its derivatives as arguments, with {{c33.hasderivat}} hypotheses, and the construction later supplies them. Any functions satisfying the identities for $t\ge0$ with the right initial values qualify, so the same lemma serves every stage of the construction. The Lean text writes $\varepsilon^4s^4$ as `(ε ^ 2 * s ^ 2) ^ 2` and $\varepsilon^4 t^2$ as `ε ^ 2 * (ε ^ 2 * t ^ 2)`, the form in which the scaled coefficients arrive from the packet construction. The conclusion is the bound above with $V_0=F$ and $V_\lambda=Z$, and the only restrictions on the parameters are $0<\varepsilon\le1/4$ and $\lambda\ge0$.

::: details The proof in three steps

1. The equation has a normal form. With $m=D^{1/4}$, the pair $w=mV$, $p=(D\,V'+\varepsilon^4s^3V)/m$ solves the planar system $w'=\rho\,p$, $p'=\rho\,\kappa\,w$ with $\rho=D^{-1/2}$ and $\kappa=2+\varepsilon^4s^2/(1+\varepsilon^4s^4)$. This is [[Euler.PacketGrowth.solves_normalForm]]. In a clock $\theta$ with $\theta'=\rho$ the system is $w_{\theta\theta}=\kappa w$.
2. On $[0,1]$ the coefficient satisfies $0\le\kappa\le h^2$ with $h=\sqrt2\,m(1)^2$. For two solutions of one such system, the first with $w>0$ and $p=0$ at the start and the second with $p\ge0$ there, the theorem `PDE.Analysis.ODE.Sturm.Solves.div_add_tanh_le` of LeanPDE says that the quotient $w_2/w_1$ of the amplitudes exceeds its initial value by at least $\tanh(h\,\Delta\theta)/h$ times the initial value of $p_2/w_1$, which is $\lambda$ here. The quotient of the two amplitudes here is $Z/F$, which starts at $1$, so $Z(1)/F(1)\ge1+\lambda\tanh(h\,\theta(1))/h$.
3. For $\varepsilon\le 1/4$, $m(1)^2=\sqrt{1+\varepsilon^4}\le257/256$, and the clock satisfies $\theta(1)\ge1/m(1)^2$. So $h\,\theta(1)\ge\sqrt2$ and $\tanh(h\,\theta(1))/h\ge\tfrac{256}{257}\tanh(\sqrt2)/\sqrt2$. The quotient $Z/F$ is nondecreasing for $t\ge0$, which is [[Euler.PacketGrowth.scalarODE_div_monotoneOn]], and that carries the bound from $t=1$ to every $t\ge1$.

The quotient makes sense because $F>0$, which is [[Euler.PacketGrowth.scalarODE_global_positive]]. With $c$ the constant of the certificate below, the three steps give $Z\ge(1+c\lambda)F$ for $t\ge1$, and $1+c\lambda\ge c(1+\lambda)$ because $c\le1$.

:::

That leaves a purely numerical fact, $0.6257391613<\tfrac{256}{257}\tanh(\sqrt2)/\sqrt2$, which lives in `Core` as [[Core.CertifiedBounds.euler_reduction_integral_lower]]. The comparison is close. At $\varepsilon=1/4$ the exact coefficient of $\lambda$ at time one is $I(1)\approx0.628068$, which I checked by solving the ODE numerically, and the bound gives approximately $0.6257392$. The value $\tanh(\sqrt2)/\sqrt2$ is approximately $0.628183$, so almost all the loss comes from the crude bound on $m(1)^2$. The certificate is named after the integral because the original Lean proof bounded $I(1)$ as the paper does: it compared $F$ with $\cosh(\sqrt2\,t)$ and integrated $\operatorname{sech}^2(\sqrt2\,t)$ in closed form with SymLean's `cas`. That proof is kept in the library `EulerOriginal`, as `Euler.PacketGrowth.scalarODE_reduction_integral_one_lower_rational` in `Euler/Original/Amplification/Stability/Relative.lean`.

## One certificate, from integers to the theorem

::: plain
The original planar proof of the Boussinesq theorem rests on windows of an ordinary differential equation, and the windows are proved by certificates that Lean's kernel checks. The forced Euler proof reads certificates of the same kind. One piece of one certificate of the original proof, followed through its files, shows how a record of integers becomes a clause of a theorem.
:::

[Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) explains the checker. The walk below goes through the library `BoussinesqBlowupOriginal`: every module it names lies under `BoussinesqBlowup/Original/`, as the first lines of the excerpts say. The default proof of the Boussinesq theorem reads no certificate. The certificates that the default library keeps, those of the dressed windows on the first cell, reach the forced Euler theorem by the same steps: pieces decided one by one, chunks checked against a crossing box, covers of the hump lengths, and one theorem, [[BoussinesqBlowup.Num.landingWindowsW_of_dcerts]], that turns passing certificates into windows, which [[EulerBlowup.Num.Cert.theorem01prime]] hands to the ring theorem.

Take the family OT3H, which follows the undressed run through the over-tilt window of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation), and in it the chunk for hump lengths $D\in[1.53,1.54]$. Its pieces are records of integers, each a [[BoussinesqBlowup.Num.PieceCert]], kept in three lists. Here is the first piece of the first list without its cuts, and the theorem at the end of its file, which says that the checker accepts every piece of the list.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153_p0
def ot3_l153_p0 : List PieceCert := [
  { u0 := 0, len := 106609210379114384,
    lo := #[[1152883072403808768, 1612076592230164224, 574427244202030784, 20676856675469164, (-157272075773548640)],
           [1614371836802896384, 1150964184470923392, (-35908398911581080), 976491870464342144, (-8542419208712775680)],
           [337966538710211392, (-101902871818152768), (-602392721066120448), (-1405089712511488512), 9591996980787818496]],
    hi := #[[1152921505759785216, 1625014489350673408, 576848200217635584, 18951758860269708, (-143092214334133392)],
           [1622698844610622976, 1155661939973655040, (-34670343811094240), 931164348842468864, (-8011520200843247616)],
           [341001125989603840, (-98981091116332688), (-593271553160009088), (-1396066231732709120), 9445818254927052800]],
...
theorem ot3_l153_p0_ok : ot3_l153_p0.all (checkPiece (otField3F hTab) ot3_l153_P) = true := by
  decide +kernel
```

Every integer is a multiple of $2^{-60}$, and $2^{60}=1152921504606846976$. The piece starts at $u=0$ and has length $106609210379114384/2^{60}=0.09246875$. Its cuts, left out above, split it into 86 leaves. The three rows of `lo` and `hi` are the lower and upper faces of the three states $C$, $\Phi$ and $r=V/\Theta$, each a polynomial of degree 4 in $t=u-u_0$. Decoded, the faces of $C$ are

$$
0.9999667+1.3982536\,t+0.4982362\,t^2+\dots\ \le\ C\ \le\ 1.0000000+1.4094754\,t+0.5003361\,t^2+\dots
$$

The start box `BoussinesqBlowup.Num.Cert.OT3H.ot3h_init` (`BoussinesqBlowup/Original/Num/Cert/OT3H/OT3_Params.lean`) puts $C$ in $[0.99996667,1]$, $\Phi$ in $[1.40024,1.40747]$ and $r$ in $[0.29314,0.29577]$. At $t=0$ each face of the piece lies about $10^{-9}$ outside the matching end of that box, so the tube opens around every admissible start. At the end of the piece, $u=0.09246875$, the faces hold $C$ between $1.13352$ and $1.13462$ and $r$ between $0.28014$ and $0.28308$.

The theorem `ot3_l153_p0_ok` is where the kernel works. The tactic {{c33.decidekernel}} asks it to reduce the Boolean `ot3_l153_p0.all (checkPiece (otField3F hTab) ot3_l153_P)` to `true` by evaluating the definitions, piece by piece and leaf by leaf, all the way down to additions, products and comparisons of numerals. The parameters `ot3_l153_P` give $\psi_0^2\in[0,10^{-4}]$, $\tan\psi_0/\psi_0\in[1,1.0000334]$, the value $\sigma_v$ in $[1.40024,1.40752]$ and $D\in[1.53,1.54]$, and the check holds for all of them at once.

The chunk bundles the range of $D$, the parameter boxes, the start box and its 6 pieces, the three lists joined end to end, with the two constants of a barrier check: the lower wall of $r$ stays above $-1$ up to $u=1.54$.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153
def ch_l153 : OTChunk := ⟨1.53, 1.54, ot3_l153_P, ot3h_init, ot3_l153, 1775499117094544384, ONE⟩
```

The sub-box SB0 then checks the chunk against its crossing box. The Boolean `BoussinesqBlowup.Num.OTChunk.ok` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`) asks that the chain of pieces holds from the start box, that the barrier holds, that the start box contains the crossing box of SB0, that the parameter boxes are right, and that the chain covers the times it is read on. The second theorem says that four landing chunks cover $D$ from $1.51$ to $1.55$, and the third joins each chunk's check to the per-piece checks.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.SubBox0.OT3_Launch
theorem ch_l153_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_l153).ok hTab pre = true := by
  decide +kernel
```

```lean
-- from BoussinesqBlowup.Original.Num.Cert.SubBox0.All
theorem land_cov : chunksCover landChunks 1.51 1.55 = true := by decide +kernel
...
theorem chunks_all :
    ∀ ch ∈ thetaChunks ++ posChunks ++ landChunks ++ [BoussinesqBlowup.Num.Cert.OT3H.ch_e155],
    ch.ok hTab pre = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F hTab) ch.P pc = true := by
```

Each piece is decided once, in its OT3H file, and the chunk's Boolean once, in SB0, with the chain of pieces included. The undressed windows are stated for $c_0=0$, so SB0 is the only undressed sub-box. It forms a list of its own, the kernel checks that its start range contains $C_0=\psi_0c_0=0$, and its own theorem supplies the rest.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.All
def subBoxes : List SubBoxCert :=
  [SubBox0.sb0]

theorem subBoxes_cover : subBoxesCover subBoxes = true := by
  decide +kernel
```

Up to here everything is data and evaluation. The step to mathematics is a theorem proved once, for any certificates that pass. In the original library `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`) takes a table of the smooth step with its soundness, a list of undressed sub-boxes that pass, one of which contains $C_0=0$, and a list of dressed cells that pass and cover the axis, and concludes the Boussinesq statement.

```lean
-- from BoussinesqBlowup.Original.Outline
theorem gradientBlowup_of_certs (tab : List HCell) (hs : TableSound tab)
    (lU : List SubBoxCert) (hlU : ∀ S ∈ lU, S.Valid tab) (hcovU : subBoxesCover lU = true)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    GradientBlowup := by
  exact theorem01'' (landingWindowsODE_of_certs tab hs lU hlU hcovU lD hlD hcovD)
```

The unconditional theorem applies it to the certificates of the package, the table [[BoussinesqBlowup.Num.hTab]] with [[BoussinesqBlowup.Num.hTab_sound]], the undressed sub-box SB0 with `BoussinesqBlowup.Num.Cert.subBoxes_ok` and `BoussinesqBlowup.Num.Cert.subBoxes_cover` (both in `BoussinesqBlowup/Original/Num/Cert/All.lean`), and the dressed cells.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.Final01
theorem gradientBlowup : GradientBlowup :=
  gradientBlowup_of_certs hTab hTab_sound subBoxes subBoxes_ok subBoxes_cover
    dSubBoxes dSubBoxes_ok dSubBoxes_cover
```

![Three tubes over u from 0 to 1.54, their widths on a log scale, and two columns of declarations joined by a red arrow.](assets/ch33-certificate-anatomy.png "The chunk ch_l153 of the family OT3H. Top left: the lower and upper faces of the three tubes over its 6 pieces, with the landing stretch that landOK reads shaded. Top right: the width of each tube at the end of every piece, 237 leaves in all. Bottom left: the declarations that carry the chunk to the theorem of the original library, with the modules they live in, all below BoussinesqBlowup.Original. Bottom right: the soundness theorems, proved once for any certificate that passes. The red arrow is the original gradientBlowup applying gradientBlowup_of_certs to the certificates.")

[Figure 33.4](#/chapter/reading-the-lean-proof/figure-ch33-certificate-anatomy) draws the whole chunk. Over $u\in[0,1.54]$ the tube for $C$ climbs from 1 to about 4, $\Phi$ from 1.4 to about 2.3, and $r$ falls to near 0. The landing check `BoussinesqBlowup.Num.OTChunk.landOK` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`) reads $C$, $\Phi$ and $\beta-1$ on the last stretch, $u\in[1.53,1.54]$. The tubes widen as they go, and at the end of the chunk the widest, the tube for $C$, is still under three hundredths wide. The 6 pieces hold 237 leaves between them, from 3 to 111 a piece.

The left column of the figure is data and Booleans that the kernel evaluates. The right column is ordinary proofs about the checker: `BoussinesqBlowup.Num.checkPiece_sound` (`BoussinesqBlowup/Original/Num/Check.lean`) says that a solution starting in a passing piece stays inside it, `BoussinesqBlowup.Num.chainOK_sound` (`BoussinesqBlowup/Original/Num/Check.lean`) joins passing pieces into one tube, and `BoussinesqBlowup.Num.landing_chunk` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`) bounds $C$, $\Phi$ and $\beta-1$ at the landing for a passing chunk. Only the original `BoussinesqBlowup.Num.Cert.gradientBlowup` (`BoussinesqBlowup/Original/Num/Cert/Final01.lean`) joins the columns. How the integers were found plays no part in the proof. Integers that do not describe a true enclosure make the Boolean `false`, and then the file does not check.

## The constant certificates of the OpenAI proofs

::: plain
Several steps of both OpenAI proofs end in an inequality between explicit real numbers built from square roots, exponentials and logarithms. A certificate is a Lean proof of one such inequality. I collected these certificates in one file of the Core library, where their numerical proofs are easy to audit. The constants are the ones the proofs need, not the best possible ones.
:::

The pulse energy shows how exact integration and numerical enclosure prove different steps of one estimate. In [[NavierStokes.RadialSchedule.pulse_negative_energy_integral]], `cas` proves

$$
\int_0^{13}\frac12 e^{-2z}\,dz=\frac{1-e^{-26}}4.
$$

Then [[NavierStokes.RadialSchedule.pulse_energy_debt_bounds_tight]] uses [[Core.CertifiedBounds.pulse_energy_debt_lower]] for the lower bound $0.2499999999987$ and positivity of $e^{-26}$ for the upper bound $1/4$.

::: details The six certificates

The certificates are collected in `Core/Numerics/CertifiedBounds.lean`. Its public imports provide the `cega` tactic and the inclusion extensions it uses, and a private import provides FloatLib's `interval` tactic:

```lean
-- from Core.Numerics.CertifiedBounds
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import FloatLib.Numerics.Automation.Interval
```

The six public declarations are:

- [[Core.CertifiedBounds.euler_reduction_integral_lower]] proves the Euler comparison bound $0.6257391613<\tfrac{256}{257}\tanh(\sqrt2)/\sqrt2$.
- [[Core.CertifiedBounds.chart_log_ratio_mem_Ioo]] places $\rho_g=\log(4-\sqrt2)/\log(4+\sqrt2)$ in $(0.562471372415,\,0.562471372417)$, an interval of width $2\cdot10^{-12}$.
- [[Core.CertifiedBounds.pulse_energy_debt_lower]] proves $(1-e^{-26})/4>0.2499999999987$.
- [[Core.CertifiedBounds.pulse_integral_lower]] proves $0.24504923279<\tfrac{5101}{20000}e^{-1/25}-\tfrac{1102901}{20000}e^{-20}$, the explicit lower comparison for the pulse integral.
- [[Core.CertifiedBounds.pulse_integral_upper]] proves the matching upper comparison $\tfrac14-\tfrac{103}{20000}e^{-1/25}<0.24505193439$.
- [[Core.CertifiedBounds.exterior_exp_upper]] proves $e^{1/5}<1.22140275817$.

The Euler and chart certificates are single calls of FloatLib's `interval` tactic, the chart one with Taylor degree 32. The other four bound combinations of exponentials such as $e^{-26}$ and $e^{-1/25}$ by rational constants, and each is a single call of `cega`, which proves such comparisons by checked rational interval arithmetic.

:::

::: details Where each certificate is used

The table lists the first consumer of each certificate and what the bound buys there.

| Certificate | Consumer | Use |
| --- | --- | --- |
| $0.6257391613<\tfrac{256}{257}\tanh(\sqrt2)/\sqrt2$ | [[Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational]] | $V_\lambda\ge0.6257391613\,(1+\lambda)V_0$ after scaled time one, carried into the slope growth bounds |
| $0.562471372415<\rho_g<0.562471372417$ | [[NavierStokes.ChartScales.rho_mem_Ioo]] | both endpoints bound the chart exponent $\rho_g$ of [Chapter 23](#/chapter/the-auxiliary-torus) |
| pulse lower and upper comparisons above | [[NavierStokes.PulseAmplitude.pulseConstant_lower]], [[NavierStokes.PulseAmplitude.pulseConstant_upper]] | bounds on $K_b$ feed the corrected amplitude in $(0.985,1.021)$ and its $\eta$-derivative bound of $79$ times the combined scale, [[NavierStokes.CorrectedPulseAmplitude.amplitude_spec]] |
| $(1-e^{-26})/4>0.2499999999987$ | [[NavierStokes.RadialSchedule.pulse_energy_debt_bounds_tight]] | the pulse energy debt, within $1.3\cdot10^{-12}$ of $1/4$ |
| $e^{1/5}<1.22140275817$ | [[NavierStokes.SelectedCycleResidualBounds.base_exterior_jetRate]] | controls the exterior heat radius inside the chosen outer radius $2R$, where $R$ is the right end of the active cone |

The first row shows why a lower bound matters: a relative error divides a state error by the growth. Each consumer chooses the margin it passes on. [[Euler.PacketFrameStability.scalarODE_relative_state_consequences]] uses the coarser reciprocal $10^6/625739\approx1.5981$, and [[Euler.PacketMovingFrame.neighborStabilityConstant]] is $4\cdot10^8$ times that reciprocal, about $6.392\cdot10^8$.

:::

### How one certificate is proved

::: plain
A computer can compare fractions exactly. The tactic replaces every operation of the formula by an operation on intervals: the square root, the hyperbolic tangent, the multiplication and the division each turn an interval that contains their input into an interval that contains their output. Each operation carries a theorem saying so. The last step compares two fractions, so no floating point rounding enters the proof.
:::

The Euler certificate is one call of FloatLib's `interval` tactic:

```lean
-- from Core.Numerics.CertifiedBounds
theorem euler_reduction_integral_lower :
    (6257391613 / 10000000000 : ℝ) <
      (256 / 257) * Real.tanh (Real.sqrt 2) / Real.sqrt 2 := by
  interval
```

The tactic reads the goal as an expression and evaluates it on intervals whose endpoints are integers times $2^{-64}$, lower endpoints rounded down and upper endpoints rounded up. The elementary functions come with certified rational enclosures: the square root from an integer square root, the exponential behind $	anh$ from a Taylor polynomial of degree 16 with a proved remainder bound. The goal holds once the lower endpoint of the right side exceeds $0.6257391613$. That comparison is a closed Boolean check, which Lean's kernel evaluates, and the soundness theorem of the evaluator turns it into the inequality between real numbers. A goal with variables would also be split into smaller boxes when the first enclosure is too wide; a goal between constants needs no split.

In the exponential enclosure a rational argument is divided by a power of two until it is small, enclosed by a Taylor sum with a proved remainder bound, and reconstructed by repeated squaring. The degree is the Taylor degree on the reduced argument.

::: details The chart ratio certificate

The chart ratio certificate [[Core.CertifiedBounds.chart_log_ratio_mem_Ioo]] places a quotient of two logarithms in an interval of width $2\cdot10^{-12}$. It splits the membership into its two strict inequalities and proves each with a higher Taylor degree than the default:

```lean
-- from Core.Numerics.CertifiedBounds
theorem chart_log_ratio_mem_Ioo :
    Real.log (4 - Real.sqrt 2) / Real.log (4 + Real.sqrt 2) ∈
      Set.Ioo (562471372415 / 1000000000000 : ℝ) (562471372417 / 1000000000000) := by
  constructor <;> interval (degree := 32)
```

With the default degree 16 the enclosure of the quotient is about $3\cdot10^{-11}$ wide, too wide for either endpoint; degree 32 brings it below the margin. Division needs a denominator interval that excludes zero, and the logarithms need positive arguments, which the enclosures of $4\pm\sqrt2$ provide.

Inside FloatLib, the logarithm enclosure reduces an argument to $2^k r$ with $r$ in $[1,2)$, sets $t=(r-1)/(r+1)$, and bounds the series for $\log(1+t)-\log(1-t)$. Mathlib supplies the Taylor remainder theorem. Monotonicity extends these point enclosures to the input interval.

:::

[Figure 33.5](#/chapter/reading-the-lean-proof/figure-ch33-certificates) follows the Euler certificate through its interval operations, then shows the numerical slack at all seven public endpoints.

![Top: an enclosure of the square root of two feeds a hyperbolic tangent enclosure and a positive division, followed by the exact comparison proving the Euler lower bound 0.6257391613. Bottom: numerical slack at the seven certificate endpoints, with the two chart endpoints shown separately and the pulse debt having the smallest slack.](assets/ch33-certificates.png "The constant certificates. Top: the interval tactic encloses the square root of two with endpoints in 2⁻⁶⁴ℤ, the hyperbolic tangent with Taylor degree 16, and the quotient by interval division, then compares the endpoints in a Boolean check run by Lean's kernel. Bottom: distances from the proved endpoints to the corresponding real expressions, evaluated with mpmath at 80 decimal digits. For a lower endpoint the slack is value minus endpoint, and for an upper endpoint it is endpoint minus value. These numerical bars illustrate the certificates. The proofs use exact rational arithmetic.")

The pulse energy debt has the smallest slack. The statement amounts to $e^{-26}<5.2\cdot10^{-12}$, while $e^{-26}\approx5.11\cdot10^{-12}$, and the slack is a quarter of the difference.

### Bounds over parameter ranges

The six certificates above concern fixed numbers. Other estimates must hold throughout a range of inputs. The `cega` tactic, imported from `CAS.CEGA`, constructs checked enclosures over those ranges. For example, the inverse cover map used to compare Navier–Stokes sources gives a geometric estimate. In coordinates its inverse sends

$$
(a,b)\longmapsto\left(\frac{5a-b}{14},\frac{3b-a}{14}\right).
$$

The product space uses the maximum norm. On its unit ball, $|a|,|b|\le1$, two calls bound the absolute values of both output coordinates by $3/7$:

```lean
-- from NavierStokes.Actual.Signed.Native.Bounds.Basic
    · cega [enclose a in [-1, 1], b in [-1, 1]] ((5 * a - b) / 14)
    · cega [enclose a in [-1, 1], b in [-1, 1]] ((3 * b - a) / 14)
```

The box bounds are proof obligations, discharged from the surrounding hypotheses. The estimate covers every point of the box, with no sampling step. [[NavierStokes.SelectedSignedNativeBounds.norm_coverEquiv_symm_le_mul]] turns these coordinate certificates into

$$
\|C^{-1}y\|\le\frac37\|y\|.
$$

The gain survives iteration: [[NavierStokes.SelectedSignedNativeBounds.norm_coverPower_symm_le_mul]] proves $\|C^{-d}y\|\le(3/7)^d\|y\|$ for $d\in\mathbb N$. A call with one variable, `cega [enclose x in [0, 1 / 2]] (exp x)`, gives the bound $e^x\le2$ in [[Euler.PacketPerturbation.integral_absorb]] above. The original Euler proof also used an enclosure in two variables for its inverted Riccati comparison, which the default proof no longer needs. It is kept in the library `EulerOriginal`, in `Euler/Original/Amplification/Growth/Inversion.lean`. CAS checks an identity, derivative or integral, and CEGA checks an inequality on a specified domain. Both produce proofs checked by Lean.

## The challenge and the solution

::: plain
Each result comes as a pair of modules. The challenge states it using Mathlib alone and leaves the proof as `sorry`. The solution states it again with the library's definitions, which carry the same names, and proves it in a few lines that call the library.
:::

The five challenge modules are `ComparatorChallenges.BoussinesqBlowup`, `ComparatorChallenges.EulerBlowup`, `ComparatorChallenges.AffineCore`, `ComparatorChallenges.NavierStokes` and `ComparatorChallenges.Euler`. Each imports only Mathlib, defines its derivatives, equations and solution classes, states its theorems and ends with `sorry`. A challenge proves nothing. It fixes what has to be proved, in a file short enough to read completely, and it is the only Lean of the package that has to be trusted. The package has three more challenge modules, `ComparatorChallenges.DeGregorioBlowup`, `ComparatorChallenges.DeGregorioBlowupExtended` and `ComparatorChallenges.NavierStokesNonuniqueness`, for the two proof families outside this book.

A solution never imports its challenge, and it could not. Both declare the same names, `BoussinesqBlowup.R2`, `BoussinesqBlowup.curl2` and the rest, and one environment cannot hold two declarations with one name. The two are compiled apart, and only the Comparator sees both.

The Boussinesq solution restates the theorem over the library's vocabulary and derives it from [[BoussinesqBlowup.Num.Cert.gradientBlowup]], which gives a staircase `S` and thirteen clauses. In the default library that theorem is [[BoussinesqBlowup.gradientBlowup_of_affineCore]], so the solution rests on the whole affine-core proof and on no certificate.

```lean
-- from BoussinesqBlowup.Solution
import BoussinesqBlowup.Num.Cert.Final01
...

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

open BoussinesqBlowup in
theorem boussinesq_smooth_force_blowup :
    ∀ κ : ℝ, 0 < κ →
    ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
      ClassicalBoussinesq κ T θ p u fu fθ ∧
      (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧ (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
      HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
      SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
      (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ g τ) ∧
      (∃ M : ℝ, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
      (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
      (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
      (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
          θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t) := by
  intro κ hκ
  obtain ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    BoussinesqBlowup.Num.Cert.gradientBlowup κ hκ
  refine ⟨T, hT, θ, p, fθ, u, fu, h1, h2, h3, h5, h6, h7, h8, ?_, h11, h12, h4, h13⟩
  exact ⟨fun τ ↦ S.A (S.stage τ) / 2, h10.atTop_div_const (by norm_num), h9⟩
```

The proof only reorders. The library proves that the gradient reaches half the staircase height $A_n/2$ during stage $n$ and that $A_{n(\tau)}\to\infty$ as $\tau\to T$. The challenge asks for some function $g$ with $g\to\infty$ below the gradient, and the proof takes $g(\tau)=A_{n(\tau)}/2$. The Euler solution does the same at ring radius $r_0=1$ and drops the clauses the challenge does not ask for.

```lean
-- from EulerBlowup.Solution
import EulerBlowup.Num.Cert.FinalPrime
...

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

open EulerBlowup in
theorem euler_smooth_force_blowup :
    ∃ (T : ℝ) (_ : 0 < T) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ),
      ClassicalEuler T u f p ∧
      HasCompactSupport (u 0) ∧
      (∀ i : Fin 3, SmoothForce T (fun z ↦ (f z.1 z.2) i)) ∧
      (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
      (∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ,
        (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
          IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M) ∧
      (∀ T' < T, 0 < T' → InLipschitzClass3 T' u f) ∧
      (∀ T' < T, 0 < T' → ∀ u', InLipschitzClass3 T' u' f → u' 0 = u 0 →
          ∀ t ∈ Icc 0 T', u' t = u t) := by
  obtain ⟨T, hT, S, u, f, p, h1, _h2, h3, _h4, _h5, _h6, _h7, h8,
      _h9, _h10, _h11, _h12, h13, h14, h15, _h16, h17, h18⟩ :=
    EulerBlowup.Num.Cert.theorem01prime 1 one_pos
  refine ⟨T, hT, u, f, p, h1, h3, h8, ?_, h15, h17, h18⟩
  refine ⟨fun τ ↦ S.A (S.stage τ) / (2 * 1), h14.atTop_div_const (by norm_num), ?_⟩
  intro τ hτ
  obtain ⟨x, _, hx⟩ := h13 τ hτ
  exact ⟨x, hx⟩
```

The AffineCore solution imports the vocabulary module and the bridge, and its proof is one name.

```lean
-- from AffineCore.Solution
import AffineCore.Statement.External
import AffineCore.Proofs.External.Theorem1
...
theorem forced_boussinesq_affine_core_blowup : AffineCore.External.Theorem1 :=
  AffineCore.External.Theorem1.proof
```

[[AffineCore.External.Theorem1.proof]] takes the library's [[AffineCore.StaircaseBlowupStatement.proof]], forgets its staircase through [[AffineCore.BlowupStatement.proof]], and moves each clause from the Boussinesq definitions to the `ChainPlanar` ones.

The OpenAI solutions work the same way. `NavierStokes.Comparator.Solution` restates the two breakdown theorems over `NavierStokes.Comparator.Definitions` and proves them by a bridge that supplies the zero datum and the force of the construction as witnesses and translates [[NavierStokesR3.theorem_1_1]] and [[NavierStokes.PeriodicPaper.periodic_corollary]] into the fields of the challenge's structures. `Euler.Comparator.Solution` does the same for its theorems over `Euler.Comparator.Definitions`. The configurations of all five pairs are quoted in [What is proved](#/chapter/what-is-proved).

## How the comparator compares

::: plain
The Comparator never compares source text. It builds both modules, exports the theorems under check with everything they depend on, and compares the challenge's theorem with the solution's term by term, together with every definition the statement mentions. Then it checks the axioms and has the proof checked again by Lean's kernel.
:::

The {{c33.comparator}} [@comparator] works in six steps, which [Figure 33.6](#/chapter/reading-the-lean-proof/figure-ch33-comparator-workflow) draws. It builds the challenge with Lake inside a landrun sandbox, which may read the whole file system but write only to `/dev` and the project's `.lake` directory. It runs lean4export on the compiled challenge, again sandboxed, and does the same for the solution. The export is a text file with one record per line. It holds the theorems under check, the permitted axioms, the constants built into the kernel and every declaration these depend on, each with its type and, for a definition or theorem, its value. The Comparator never loads a compiled `.olean` file into its own memory, since such a file is mapped in and followed pointer by pointer, and a hostile one could be built to attack it.

The fourth step is the comparison. For each name in `theorem_names` it looks the name up in both exports, checks that both are theorems, and compares name, universe parameters and type. The types must be equal as terms, far more than looking alike when printed. Then it walks every constant the type mentions with a worklist. Each must exist in both exports and be equal there in full, value included, and the constants its value mentions join the worklist. The walk covers `curl2`, the `Fin 2` it is built on, and so on down through Mathlib to the declarations that the kernel treats specially.

The fifth step checks that the solution's theorem uses no axioms beyond `permitted_axioms`, following every constant its proof mentions. The sixth replays the solution's export into Lean's kernel, which re-checks every declaration from scratch. With `enable_nanoda` set it would also hand the export to `nanoda_bin`, a separate kernel for Lean written in Rust. All ten configurations, the seven standard ones and the three statement-only ones, leave it off, because the interval certificates behind the `cega` proofs export to a file too large for nanoda.

When all six steps pass, the Comparator guarantees that the named theorem in the solution proves the same statement as in the challenge, uses no axioms outside the list, and is accepted by the kernel. The statement is the challenge's own, down to the definitions under it. A definition of `ClassicalBoussinesq` that dropped a clause, a `pd` with a different convention at non-differentiable points or a stray instance would each change a compared term and stop the check.

![A flow diagram. The challenge module and the solution module enter a landrun sandbox, where they are built and exported with lean4export. The exported theorem types are compared, the axioms are checked against the permitted list, and the solution is replayed in the Lean kernel. The output is acceptance.](assets/ch33-comparator-workflow.png "The Comparator workflow for one challenge, schematic. Both modules are built and exported inside a landrun sandbox. Each target in theorem_names must have the same type, with the same definitions, in both exports. The solution may use only the permitted axioms, and its proofs are replayed by Lean's kernel.")

## Why the order of declarations matters

::: plain
The comparison is symbol by symbol, and a few of the symbols in a definition are names that Lean makes up. One such name depends on the order of the definitions in a file. So the library's copy of the statement vocabulary has to be a single module, with its definitions in the challenge's order.
:::

The plane `R2` is indexed by `Fin 2`, the type with the two elements $0$ and $1$. A numeral such as `(1 : Fin 2)` makes sense only because $2\ne0$, and Lean asks for a proof of that fact, an instance of `NeZero 2`. When it elaborates a definition that writes such a numeral, Lean proves the side condition once and stores the proof as an {{c33.auxtheorem}}. It names that theorem after the first declaration of the module that needs it, and every later declaration of the module that needs the same fact reuses it by name.

In the AffineCore challenge the first declaration with a numeral of type `Fin 2` is the rotated gradient, which the Biot-Savart law uses, and the curl follows it. The five declarations before them, the plane, the basis vectors, the two partial derivatives and the gradient size, take their index as a variable or have none, and write no such numeral.

```lean
-- from ComparatorChallenges.AffineCore
def perpGrad (ψ : R2 → ℝ) (x : R2) : R2 := -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1
...
def curl2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y => (u y) 1) x - pd 1 (fun y => (u y) 0) x
```

So the auxiliary theorem of the challenge is `ChainPlanar.perpGrad._proof_1`, and the stored body of [[ChainPlanar.curl2]] names it. The library must store the same body. If it defined `curl2` in a module of its own, the first declaration there to need the fact would be `curl2` itself, the theorem would be `ChainPlanar.curl2._proof_1`, and the two bodies would differ in that one name. The same happens if the library reorders the definitions or splits them over two modules. The mathematics would be unchanged, and the kernel would still accept the two definitions as equal, since it treats any two proofs of one proposition as the same. The Comparator does not ask the kernel. It compares the stored terms, finds two different names, and rejects the statement.

This is why `AffineCore.Statement.External` exists. It repeats the thirteen `ChainPlanar` definitions and the eight of `AffineCore.External`, in one module and in the challenge's order, and its docstring gives this reason. The proof of AffineCore works with the equal definitions of the Boussinesq library. The three structures, `SmoothForce`, `ClassicalBoussinesq` and `InLipschitzClass`, are separate types with the same fields, and `AffineCore.Proofs.External.Theorem1` bridges each copy to its twin by repacking the fields.

```lean
-- from AffineCore.Proofs.External.Theorem1
theorem classicalBoussinesq_iff {κ T : ℝ} {θ p fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2} :
    ClassicalBoussinesq κ T θ p u fu fθ ↔ BoussinesqBlowup.ClassicalBoussinesq κ T θ p u fu fθ :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩
```

The plain definitions need no bridge, and that is the kernel's view. [[AffineCore.External.Theorem1.proof]] hands on the clauses about [[ChainPlanar.curl2]] exactly as the library proves them about [[BoussinesqBlowup.curl2]], since the two curls unfold to the same term, whatever their auxiliary theorems are called. The Comparator's view is stricter, and that is why the copy has to match to the name.

The Boussinesq library meets the same rule in `BoussinesqBlowup.Main`. Its proofs need a rotated gradient, which the Boussinesq challenge does not define. In that challenge the first numeral is in `curl2`. So the library defines its own `perpGrad` after the whole challenge vocabulary, where it reuses the auxiliary theorem already named after `curl2` instead of claiming the name for itself, and a comment says so.

```lean
-- from BoussinesqBlowup.Main
/- `perpGrad` is not part of the challenge statement. It comes after the challenge's definitions so
that the first `Fin 2` literal of this module is in `curl2`, as in the challenge. Lean names the
auxiliary `NeZero 2` proof after that first declaration, and the comparator compares the names. -/
@[expose] def perpGrad (ψ : R2 → ℝ) (x : R2) : R2 := -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1
```

In `EulerBlowup.Ring` the first numeral of type `Fin 3` is in [[EulerBlowup.curl3]], as in the Euler challenge. The library inserts four definitions for the ring, the cylindrical radius, the angular momentum, the rotation about the vertical axis and axisymmetry, after `curl3` and before [[EulerBlowup.ClassicalEuler]]. They come after the first numeral, so the auxiliary theorem for `NeZero 3` keeps its name.

## Building the proofs

::: plain
Building the package means running Lean over every file, so a successful build is itself the check. The versions of Lean, Mathlib, LeanPDE, SymLean, FloatLib and the Comparator are pinned, so everyone checks exactly the same source against exactly the same dependencies. A different version of Mathlib could rename a lemma or change a definition, so the pin is part of what a green build means.
:::

The package keeps Lean `v4.35.0`, with Mathlib and the Comparator at the tag `v4.35.0`. Its four direct package dependencies are Mathlib, the Comparator, LeanPDE and SymLean; the lakefile requires LeanPDE and SymLean at `main`. `lake-manifest.json` records the revision of every dependency, LeanPDE, SymLean and FloatLib among them. A build should use that committed manifest, and `lake update` is not part of it, since it can resolve the dependencies again. The only source of the proof families followed here that imports FloatLib directly is `Core/Numerics/CertifiedBounds.lean`, for the `interval` tactic.

Lean 4 [@lean4], Mathlib [@mathlib], the Comparator [@comparator] and lean4export are distributed under the Apache License 2.0, and so are LeanPDE [@leanpde] and SymLean [@symlean], whose `cas` and `cega` tactics both programs call. FloatLib [@floatlib] is under the MIT License. The code of `BoussinesqBlowup`, `EulerBlowup` and `AffineCore` comes from fluid_lean [@fluid_lean], the project of Levent Alpöge and Tristan Buckmaster, and the code of `Core`, `NavierStokes` and `Euler` from OpenAI's NavierStokesAndEuler [@openai_repo]. Both are distributed under the Apache License 2.0, as are the Navier–Stokes and Euler challenge files, which are adapted from Formal Conjectures [@formal_conjectures]. Every file from fluid_lean keeps the copyright notice it came with. The file `NOTICE` at the root of the repository records that notice and says which files came from where.

With [elan](https://github.com/leanprover/elan) installed, from the repository root:

```sh
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The first command downloads compiled Mathlib, the second builds all seventeen default targets and the modules of LeanPDE, SymLean and FloatLib that they import, and the third prints the axioms of the headline theorems, as [the section on axioms](#/chapter/reading-the-lean-proof/the-axioms-and-the-trusted-base) explains. `lake build BoussinesqBlowup`, or the name of any other library, builds that target with the modules it needs. A full build checks the numerical certificates as well as the analytic proofs. Independent modules can run concurrently, though long import chains limit the speedup. Lake reuses unchanged compiled modules; edits to shared modules can require their dependents to rebuild.

The default build checks every proof and every numerical certificate in Lean's kernel and writes to `.lake/build`. The option `certificates` of the lakefile selects a second profile, and `-R` makes Lake read the lakefile again with the new value:

```sh
lake build -R -Kcertificates=fast
lake build -R -Kcertificates=kernel
```

The first evaluates the `cega [fast]` certificates of LeanPDE and SymLean with compiled code instead of the kernel, which trusts Lean's compiler as well, and builds into `.lake/build-fast`. The second returns to the kernel profile. No source from the proof families followed here writes `cega [fast]`, so the profile changes the certificate checks in LeanPDE, SymLean, `DeGregorio` and `NavierStokesNonuniqueness`. To check only the OpenAI certificates once the dependencies are built:

```sh
lake env lean -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  -Dweak.linter.style.longFile=1500 -DwarningAsError=true Core/Numerics/CertifiedBounds.lean
```

The `-D` options repeat the settings of `standardOptions` that matter here; the targets for the proof families followed here all receive these `standardOptions`.

## Running the Comparator

::: plain
The check needs Lean with Lake, the Comparator, lean4export and the sandbox landrun. The Comparator builds the challenge and the solution itself, inside its sandbox, so the solution must not have been built before. A reader who trusts the five challenge files does not need to read the thousands of files behind them.
:::

The Comparator is a dependency of the package, at the tag that matches the toolchain, and `lake exe comparator` builds and runs it. It needs two programs on the `PATH`: [landrun](https://github.com/Zouuup/landrun), which confines the build to its workspace and must be built from its main branch, and lean4export, which writes the declarations in Lean's export format. The environment variables `COMPARATOR_LANDRUN` and `COMPARATOR_LEAN4EXPORT` can name the two programs instead. In a fresh clone, with its own `.lake` directory:

```sh
lake exe cache get
lake exe comparator ComparatorChallenges/BoussinesqBlowup.json
```

The same command with `EulerBlowup.json`, `AffineCore.json`, `NavierStokes.json` or `Euler.json` checks the other four pairs. `lake exe cache get` downloads compiled Mathlib, which the Comparator's documentation allows as long as the cache is trusted. On one thread the replay took 585 s for NavierStokes, 925 s for AffineCore and 1,104 s for Euler, and on 23 October 2026 8,359 s for EulerBlowup and 12,452 s for the original planar proof of BoussinesqBlowup, and in the two long runs most of that time went to the interval certificates. The Comparator has not been run since the default proofs of levels 5 to 7 were shortened. The BoussinesqBlowup challenge now replays the proof from the affine-core theorem, which reads no certificate. The proofs of the three challenges outside this book are too large for that replay. Their configurations `DeGregorioBlowup.statement.json`, `DeGregorioBlowupExtended.statement.json` and `NavierStokesNonuniqueness.statement.json` are for a patched Comparator, described in `ComparatorChallenges/README.md`, that keeps the statement, definition and axiom checks and skips the replay. The Comparator the package pins ignores the `kernel_replay` key and replays the proofs anyway, so it must not be run on those three configurations. The kernel's check of those proofs then comes from the default build. The Comparator's README gives the sandboxed form of the command, which runs it under `systemd-run` with Unix sockets forbidden to the processes it starts. That guards against a known weakness of landrun that the Comparator's documentation expects Linux 7.1 to remove. The command must not run as a privileged user.

A run succeeds when, for each challenge, the listed theorems have the same statements in the challenge and the solution, the solution uses only the permitted axioms, and Lean's kernel accepts the proofs, with the build confined to a sandbox. The guarantee assumes, as the Comparator states, that landrun holds its sandbox, that the kernel is correct, and that the solution was not compiled before, since compiling a hostile file could tamper with the build of the challenge. On failure the run stops at the first difference it finds. A Comparator result is a statement about the declarations exported from one source tree and one set of pinned dependencies, so a change to the proofs or to a dependency needs a new run.

## The axioms and the trusted base

::: plain
A checked proof is only as good as what it trusts. Here that is the kernel, three standard axioms, the statements in the challenge files, and the programs that build and sandbox the check. Neither the proof scripts nor the tactics nor the programs that found the certificates are on the list.
:::

A short script outside the libraries prints the axioms of the headline theorems and of the library theorems they come from. Below are its lines for the five results of this book. The lines left out import the two proof families outside the book and print the axioms of nine more declarations, their main theorems and certificates.

```lean
-- from scripts.PrintAxioms
import BoussinesqBlowup.Solution
import EulerBlowup.Solution
import AffineCore.Solution
import NavierStokes.Comparator.Solution
import Euler.Comparator.Solution
...
#print axioms boussinesq_smooth_force_blowup
#print axioms BoussinesqBlowup.Num.Cert.gradientBlowup
#print axioms euler_smooth_force_blowup
#print axioms EulerBlowup.Num.Cert.theorem01prime
#print axioms forced_boussinesq_affine_core_blowup
#print axioms AffineCore.StaircaseBlowupStatement.proof
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_R3
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_periodic
#print axioms NavierStokesR3.theorem_1_1
#print axioms NavierStokes.PeriodicPaper.periodic_corollary
#print axioms Euler.euler_breakdown_R3
#print axioms Euler.exists_compact_smooth_euler_singularity
#print axioms Euler.exists_compact_smooth_euler_gradient_blowup
...
```

It runs with `lake env lean scripts/PrintAxioms.lean`, after the libraries are built. Each line lists every axiom the theorem depends on. The permitted three are `propext`, `Quot.sound` and `Classical.choice`, and theorems about Mathlib's real numbers generally use all of them. In the kernel profile every line of the printout reads `[propext, Classical.choice, Quot.sound]`. A step left unproved would show as `sorryAx`, and a declared axiom under its own name. The source of the libraries declares no axiom and uses neither `sorry` nor `native_decide`. The only occurrences of `sorry` in the package are the deliberate ones that close each theorem of the challenge files.

Two more scripts list the theorems that the Original libraries prove by the original routes, seven in all: `scripts/PrintAxiomsOriginal.lean` for the planar Boussinesq theorem, the four theorems of the three replaced steps of the unforced Euler proof and the run invariant of the Navier–Stokes proof, and `scripts/PrintAxiomsOriginalTilt.lean` for the exponential tilt, whose modules cannot be imported together with the others. They run in the same way, after `lake build BoussinesqBlowupOriginal EulerOriginal NavierStokesOriginal`.

The two OpenAI solution files also end with `#print axioms` for each of their final theorems, so opening `NavierStokes/Comparator/Solution.lean` or `Euler/Comparator/Solution.lean` in an editor shows the same answer.

The {{c33.trustedbase}} starts with the kernel. Lean's kernel is small but not itself verified. The Comparator could also run {{c33.nanoda}}, a second implementation of the same type theory written apart from it, but the `cega` certificates are too large for it, so the configurations leave it off. The certificates add one thing to the kernel. `decide +kernel` has the kernel evaluate Booleans on numerals, and the kernel does arithmetic on natural number numerals with a big-integer library rather than by unfolding successors. That arithmetic is part of the kernel and is trusted like the rest of it. The integer operations of the checker are written to finish in natural number operations for this reason, as [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) explains. The `cega` proofs rest on the same arithmetic, since their interval certificates are checked by kernel reduction too, and so do the six constant certificates of the OpenAI proofs, where all the exact rational arithmetic of a Taylor evaluation runs through that fast path. None of this adds an {{c33.axiom}}. The alternative `native_decide` would compile the Boolean to machine code and trust the compiler as well; no mathematical source file in these developments invokes it. The fast build profile also uses native evaluation for `cega [fast]` checks in LeanPDE, SymLean, `DeGregorio` and `NavierStokesNonuniqueness`; the default kernel profile keeps these checks in the kernel.

The rest of the base is the statement side: the five challenge files, Mathlib at its pinned revision, which they import, and the lakefile. The build side adds Lake, lean4export, landrun and the operating system under it. Everything else in the package is checked, not trusted: the whole library, the tactics that produced its proof terms and the certificate integers, whatever produced them.

## Finding a lemma

::: plain
Every declaration named in this book is one declaration of the package, and a reader can find it in two steps. The name gives the directory, and a search gives the file. Inside Lean, a file that imports a Solution can display any declaration under it.
:::

Namespaces mostly follow directories. [[BoussinesqBlowup.Num.Cert.HB01234.dOmBig]] lives in `BoussinesqBlowup/Num/Cert/HB01234/`, and [[BoussinesqBlowup.Layer.cnorm_good_forces_le]] in `BoussinesqBlowup/Layer/`. The file inside the directory is not always in the name. That lemma lives in `Layer/Force/Total.lean`, [[EulerBlowup.Ring.Tower.towerExists_ring]] in `EulerBlowup/Tower/TheoremK.lean`, and every `ChainPlanar` definition lives in `AffineCore/Statement/External.lean` and in the AffineCore challenge, with the bridges for its three structures in `AffineCore/Proofs/External/Theorem1.lean`. The modules of Cm24 sit under `BoussinesqBlowup/Analysis/` and declare the namespace `BoussinesqBlowup.Analysis`, so [[BoussinesqBlowup.Analysis.cnorm]] lives in `BoussinesqBlowup/Analysis/Basic.lean`. The OpenAI libraries name files by subject and keep mathematical names in the namespaces, so the file `NavierStokes/Profiles/Radial/Schedule.lean` declares its lemmas in the namespace `NavierStokes.RadialSchedule`. The node pages of this book give the module and the source lines of every linked declaration, and a search finds any declaration by its last component. A declaration of an Original library has the namespace of its default twin, and its file sits under the directory `Original` of its library: the planar tower theorem `BoussinesqBlowup.Tower.towerExists` is in `BoussinesqBlowup/Original/Tower/TheoremK.lean`.

```bash
grep -rn "theorem cnorm_good_forces_le " BoussinesqBlowup
grep -rn "def ReducedRampVorticityLowerStatement " AffineCore
grep -rn "theorem ReducedRampVorticityLowerStatement.proof " AffineCore
```

AffineCore separates statements from proofs, and one convention finds both. A statement is a definition of type `Prop` named `X`, in the directory `Statement` or `Leaves` of a step. Its proof is a theorem named `X.proof`, in a module of a directory `Proofs`. [[AffineCore.LemmaS.ReducedRampVorticityLowerStatement]] bounds the quantity $W$ of the steering model from below, uniformly in a small error $\delta$.

```lean
-- from AffineCore.Skeleton.Statement.LemmaS.ReducedAnalysis
def ReducedRampVorticityLowerStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → -(K * δ) ≤ M.W τ
```

Its proof sits in `AffineCore/Skeleton/Proofs/LemmaS/Lem415C1.lean`, among the proofs of Lemma S, and its second step picks the constants. With $K=5$ and $\delta_0=1/34$, every steering system in the model hypotheses keeps $W\ge-5\delta$ up to time 1, or to its end time if that comes first, for each $\delta\le1/34$.

```lean
-- from AffineCore.Skeleton.Proofs.LemmaS.Lem415C1
theorem ReducedRampVorticityLowerStatement.proof : ReducedRampVorticityLowerStatement := by
  intro pr cLam hpr
  refine ⟨5, by norm_num, 1 / 34, by norm_num, ?_⟩
```

Inside Lean the quickest route is a scratch file in the package that imports the Solution of the library in question, like the axiom script. There `#check` shows the type of any declaration the Solution reaches, `#print` its definition, and `#print axioms` its axioms, and an editor jumps from any name to its source. I find it easiest to start from a Solution and follow names downward, as in the chain of Figure 33.4. For the Boussinesq theorem that means [[BoussinesqBlowup.Num.Cert.gradientBlowup]], then [[BoussinesqBlowup.gradientBlowup_of_affineCore]], then [[BoussinesqBlowup.boussinesq_rescale]] and [[AffineCore.StaircaseBlowupStatement.proof]]. In a file that imports `BoussinesqBlowup.Original.Solution` instead, the same route leads through the original `BoussinesqBlowup.Num.Cert.gradientBlowup` and `BoussinesqBlowup.Num.gradientBlowup_of_certs` to the analysis behind `BoussinesqBlowup.gradientBlowup_of_windows`, all in `BoussinesqBlowup/Original/`. The forced Euler solution leads the same way to [[EulerBlowup.Ring3D.theorem01prime]], and the AffineCore solution through [[AffineCore.StaircaseBlowupStatement.proof]] and the leaves of [Letters instead of numbers](#/chapter/letters-instead-of-numbers). The Navier–Stokes solution leads to [[NavierStokesR3.theorem_1_1]], with the local theorem [[NavierStokes.LocalPaper.local_theorem]] beside it in `NavierStokes/Local`, and the Euler solution to [[EulerPacketInduction.initialDatum_finite_lifespan]]. For Euler the outline offers a second route, from [[EulerPacketInduction.initialDatum_blowup]] in `Euler/Outline.lean` down to the step it names for each clause.
