import Lake

open Lake DSL

/-- The checking profile of the numerical certificates, which this package passes on to SymLean
and PDEAtlas. Both profiles check every certificate, those written `cega [fast]` included, in Lean's
kernel and build into `.lake/build`. `fast` (alias `native`) is kept so that
`lake build -R -Kcertificates=fast` still works: evaluating these certificates with compiled code
would run them in Lean's interpreter, which is slower than the kernel on them (176 s against 9 s on
one certificate we timed). -/
def certificatesMode : String :=
  match (get_config? certificates).getD "kernel" with
  | "kernel" | "fast" | "native" => "kernel"
  | value => panic! s!"Unknown certificates profile '{value}'; use kernel or fast"

package BlowupZoo where
  version := v!"0.1.0"

-- SymLean supplies the computer algebra system, with the `cas` and `cega` tactics. PDEAtlas
-- supplies the partial-derivative calculus and the fluid proof engines. FloatLib supplies the
-- verified floating-point and interval arithmetic, on which `cega` runs, and the `interval`
-- tactic. The three follow their `main` branches, and `lake-manifest.json` pins the commit of each.
require SymLean from git "https://github.com/lean-dojo/SymLean.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require PDEAtlas from git "https://github.com/lean-dojo/PDEAtlas.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require floatlib from git "https://github.com/lean-dojo/FloatLib.git" @ "main"

require "leanprover-community" / mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0"

/-- The options of the Alpöge–Buckmaster and OpenAI libraries: Mathlib's standard linter set, a
default limit of 1,500 lines per file, and warnings as errors. Mathlib's `include_str` linter is off:
the certificate modules read their data with `include_str`, and the `needs` lists below make Lake
track those files (SymLean's `embeddedInputs` facet). -/
def standardOptions : Array LeanOption := #[
  ⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`autoImplicit, false⟩,
  ⟨`weak.linter.mathlibStandardSet, true⟩, ⟨`weak.linter.style.longFile, .ofNat 1500⟩,
  ⟨`weak.linter.style.includeStr, false⟩, ⟨`warningAsError, true⟩]

/-- The options of the `Original` libraries: `standardOptions` without the limit on the length of a
line, because their modules are the modules of the original proofs with `Original` added to the
names of the copied modules they import. -/
def originalOptions : Array LeanOption :=
  standardOptions.push ⟨`weak.linter.style.longLine, false⟩

/-- The Lean arguments of the libraries that use PDEAtlas's certificates, as in PDEAtlas: one
thread per compiler, so a kernel-profile certificate module holds the checks of one declaration
at a time, PDEAtlas's linters with warnings as errors, and the certificate profile. -/
def certificateLibArgs : Array String := #[
  "-j1",
  "-Dpp.unicode.fun=true",
  "-DautoImplicit=false",
  "-DrelaxedAutoImplicit=false",
  "-Dweak.linter.mathlibStandardSet=true",
  "-Dweak.linter.style.includeStr=false",
  "-DwarningAsError=true",
  "-Dweak.cega.nativeCertificates=false"]

/-- The heartbeat budget of a declaration in the certificate libraries of
`NavierStokes/Nonuniqueness/ExactCert/`: ten times Lean's default. `cega` charges the work of the
kernel to the declaration that it proves, and a check of these libraries is one long kernel
evaluation: the first block of the gradient rows of the odd fields needs 329,352 (measured, in the
unit of `maxHeartbeats`), against the default 200,000. A check that needs more than this budget sets
its own at its declaration, with the measured number. These are weak arguments: Lake does not count
them in the trace of a module, so the value can change without a rebuild. -/
def certificateBudgetArgs : Array String := #["-DmaxHeartbeats=2000000"]

/-- The modules directly below `BoussinesqBlowup.Num`: the certificate formats, their checkers and
soundness proofs. -/
def numModules : Array Lean.Name := #[
  `Check, `CheckP, `DressedAssembly, `DressedCrossingRows, `DressedRows, `DressedRowsSmall, `Expr,
  `ExprJet, `Final, `FlatStepLookup, `FlatStepTable, `FlatStepTableData, `Kernel, `OverTilt,
  `OverTiltCert, `OverTiltCertF, `OverTiltCertP, `OverTiltRows, `OverTiltTubeP,
  `PreCrossing, `PreCrossingCert, `PreCrossingP, `RealizedRows,
  `SlabRead, `ThetaSmallDDressed, `Tube, `W6Dressed]

/-- The generated interval certificate families of the dressed landing windows, below
`BoussinesqBlowup.Num.Cert`: the first cell of the `ψ₀ c₀` axis and the Big chunks it reads. -/
def certificateFamilies : Array Lean.Name := #[`HB01234, `SubBox0]

/-- The data files that `precomputed%` (`NavierStokes/Nonuniqueness/Precomputed.lean`) reads while
Lean elaborates the modules of a library: for the module `NavierStokes.Nonuniqueness.A.B.M`, the
files `NavierStokes/Nonuniqueness/Data/A/B/M/*.bin` below the library's source directory, one of
which is the file of each declaration of the module. A library whose `needs` list
`` `@/‹library›:BlowupZoo.precomputedInputs `` rebuilds its modules when one of these files
changes, appears or disappears, as SymLean's `SymLean.embeddedInputs` does for the files of
`include_str`. -/
library_facet BlowupZoo.precomputedInputs (lib : LeanLib) : Array System.FilePath := do
  let root := `NavierStokes.Nonuniqueness
  let data := root.components.foldl (fun path part ↦ path / part.toString) lib.srcDir / "Data"
  let mut jobs := #[]
  for mod in ← (← lib.modules.fetch).await do
    unless root.isPrefixOf mod.name do continue
    let dir := (mod.name.components.drop root.getNumParts).foldl
      (fun path part ↦ path / part.toString) data
    if ← dir.isDir then
      let mut files := #[]
      for entry in ← dir.readDir do
        if entry.fileName.endsWith ".bin" && !(← entry.path.isDir) then
          files := files.push entry.path
      for file in files.qsort (·.toString < ·.toString) do
        jobs := jobs.push (← inputBinFile file)
  return Job.collectArray jobs s!"{lib.name}:BlowupZoo.precomputedInputs"

-- The libraries in the order of the blowup ladder, from `u' = u ^ p` to Navier–Stokes.

-- Level 0: the ordinary differential equation `u' = u ^ p`.
/-- The exact lifespan of `u' = u ^ p`, `PowerODE.blowup`, in `PowerODE/`. -/
@[default_target] lean_lib PowerODE where
  roots := #[]
  globs := #[.submodules `PowerODE]
  leanOptions := standardOptions

-- Level 1: Burgers' equation and scalar conservation laws.
/-- The sum-of-squares certificate that FloatLib's `interval` reads in `Burgers.Data` with
`IO.FS.readFile`, which Lake does not track by itself. -/
input_file sineExpCosLower where
  path := "Burgers/SineExpCosLower.txt"
  text := true

/-- Gradient blowup for Burgers' equation, `Burgers.gradient_blowup`, in `Burgers/`, with two
certified data in `Burgers.Data`. Its modules rebuild when `Burgers/SineExpCosLower.txt` changes. -/
@[default_target] lean_lib Burgers where
  roots := #[]
  globs := #[.submodules `Burgers]
  needs := #[`@/sineExpCosLower]
  leanOptions := standardOptions

-- Level 2: `u_t - Δu = u²` on an interval, with the bound on the lifespan.
/-- Blowup for `u_t - Δu = u²` on an interval, `Heat.blowup`, and the bound on its lifespan,
`Heat.lifespan_le`, in `Heat/`. -/
@[default_target] lean_lib Heat where
  roots := #[]
  globs := #[.submodules `Heat]
  leanOptions := standardOptions

-- Level 2.5: nonlinear wave equations, large data of negative energy and small data.
/-- Blowup for nonlinear wave equations, in `Wave/`: Levine's theorem `Wave.levine` with the bounds
on the lifespan `Wave.lifespan_le` and `Wave.lifespan_le_sqrt`, John's theorem `Wave.john`, their
maximal solutions in `ℝ³`, `Wave.levine_maximal` and `Wave.john_maximal`, and for smooth data the
solutions that are unbounded near a finite time, `Wave.levine_unbounded` and `Wave.john_unbounded`,
each with explicit data. -/
@[default_target] lean_lib Wave where
  roots := #[]
  globs := #[.submodules `Wave]
  leanOptions := standardOptions

-- Level 3: the vortex stretching model of Constantin, Lax and Majda.
/-- The explicit blowup of the vortex stretching model, `Stretching.blowup`, in `Stretching/`. -/
@[default_target] lean_lib Stretching where
  roots := #[]
  globs := #[.submodules `Stretching]
  leanOptions := standardOptions

-- Level 3.5: the generalized Constantin-Lax-Majda model with half of De Gregorio's advection.
/-- The explicit blowup of `ωₜ + ½ u ωₓ = uₓ ω`, `GeneralizedCLM.blowup`, in `GeneralizedCLM/`. -/
@[default_target] lean_lib GeneralizedCLM where
  roots := #[]
  globs := #[.submodules `GeneralizedCLM]
  leanOptions := standardOptions

-- Level 4: the De Gregorio model.
/-- The De Gregorio blowup of Chen, Hou and Huang, `DeGregorio.blowup`, in `DeGregorio/`. Its
certificates embed their data with `include_str`. -/
@[default_target] lean_lib DeGregorio where
  roots := #[]
  globs := #[.submodules `DeGregorio]
  needs := #[`@/DeGregorio:SymLean.embeddedInputs]
  allowNonModules := true
  moreLeanArgs := certificateLibArgs.push "-Dweak.linter.style.longFile=1500"

-- Level 4.5: the Hou-Luo model of the 3D axisymmetric Euler equations on the circle.
/-- The blowup theorem of Choi, Hou, Kiselev, Luo, Šverák and Yao, periodic case, `HouLuo.blowup`, in
`HouLuo/`. -/
@[default_target] lean_lib HouLuo where
  roots := #[]
  globs := #[.submodules `HouLuo]
  leanOptions := standardOptions

-- Level 5: the forced Boussinesq system.
/-- The forced Boussinesq blowup of Alpöge and Buckmaster from an explicit affine core,
`forced_boussinesq_affine_core_blowup`, in `AffineCore/`. -/
@[default_target] lean_lib AffineCore where
  roots := #[]
  globs := #[.submodules `AffineCore]
  allowNonModules := true
  leanOptions := standardOptions

/-- The forced Boussinesq blowup of Alpöge and Buckmaster, `boussinesq_smooth_force_blowup`, in
`BoussinesqBlowup/`: the statement, its proof from the affine-core theorem by rescaling the
buoyancy constant, and the planar objects and estimates that the libraries `AffineCore` and
`EulerBlowup` use, apart from the generated certificates, with the certified numbers of the
landing windows in the web of constants (`BoussinesqBlowup.Num.Constants`). The folder
`BoussinesqBlowup/Boundary/` is a separate library; see `BoussinesqBoundaryBlowup` below. -/
@[default_target] lean_lib BoussinesqBlowup where
  roots := #[]
  globs :=
    #[`Solution, `Basic, `Elementary, `Main, `Outline, `OverTiltProfile, `Reduced, `Rescaling,
      `Hypotheses, `Num.Cert.DAll, `Num.Cert.Final01, `Num.Constants].map
      (.one <| `BoussinesqBlowup ++ ·) ++
    #[`Analysis, `CurlInversion, `Evolution, `Fan, `Frame, `Hypotheses, `Kit, `Layer, `Lit,
      `Num.FlatStepTableData, `ReducedSystem, `SolutionConstruction, `StageStep, `Tower,
      `TowerData, `TowerEstimates, `Uniqueness].map (.submodules <| `BoussinesqBlowup ++ ·) ++
    numModules.map (.one <| `BoussinesqBlowup.Num ++ ·)
  allowNonModules := true
  -- Mathlib v4.37.0's `linter.longDeclaration` (200 lines per command) is off here: about fifty proofs
  -- of the layer construction are longer than that.
  leanOptions := standardOptions.push ⟨`weak.linter.longDeclaration, false⟩

/-- The generated interval certificates of the dressed landing windows, which the forced Euler
proof reads. Their tables run past the line limit. -/
@[default_target] lean_lib BoussinesqBlowupCertificates where
  roots := #[]
  globs := certificateFamilies.map (.submodules <| `BoussinesqBlowup.Num.Cert ++ ·)
  leanOptions := standardOptions.push ⟨`weak.linter.style.longLine, false⟩

/-- The original proof of level 5, beside the default one: the planar route to
`boussinesq_smooth_force_blowup`, under the name
`BoussinesqBlowup.Original.boussinesq_smooth_force_blowup`, in `BoussinesqBlowup/Original/`, with
the interval certificates of all eight cells. That theorem is the proposition of the default one:
every definition of the statement is in `BoussinesqBlowup.Main`, which both import. Its modules
are those of the original proof that the default proof changed or deleted, and the modules that
import them; they keep their declaration names, so they cannot be imported together with the
default modules of the same paths, nor with `AffineCore` or `EulerBlowup` modules that import
those. It is not a default target: `lake build BoussinesqBlowupOriginal`. -/
lean_lib BoussinesqBlowupOriginal where
  roots := #[]
  globs := #[.submodules `BoussinesqBlowup.Original]
  allowNonModules := true
  leanOptions := originalOptions

-- Level 6: the forced and the unforced Euler equations.
/-- The forced Euler blowup of Alpöge and Buckmaster, `euler_smooth_force_blowup`, in
`EulerBlowup/`. The unforced Euler blowup is the library `Euler`. The folder
`EulerBlowup/Boundary/` is a separate library; see `EulerBoundaryBlowup` below. -/
@[default_target] lean_lib EulerBlowup where
  roots := #[]
  globs :=
    #[`Constants, `Outline, `Ring, `Solution].map (.one <| `EulerBlowup ++ ·) ++
    #[`Evolution, `Geometry, `Layer, `Num, `Ring3D, `SolutionConstruction, `StageStep, `Steering,
      `Tower, `TowerData, `TowerEstimates].map (.submodules <| `EulerBlowup ++ ·)
  allowNonModules := true
  -- Mathlib v4.37.0's `linter.longDeclaration` (200 lines per command) is off here: several
  -- hundred proofs of the layer construction are longer than that.
  leanOptions := standardOptions.push ⟨`weak.linter.longDeclaration, false⟩

/-- OpenAI's unforced Euler blowup, `Euler.exists_compact_smooth_euler_singularity`, in `Euler/`.
The forced Euler blowup is the library `EulerBlowup`. -/
@[default_target] lean_lib Euler where
  roots := #[]
  globs :=
    #[`Amplification, `Breakdown, `Construction, `Correction, `Mean, `Packets, `Transverse].map
      (.andSubmodules <| `Euler ++ ·) ++
    #[`Analysis, `Compactness, `Comparator, `LocalTheory, `Scaling, `Vorticity].map
      (.submodules <| `Euler ++ ·) ++
    #[.one `Euler.Outline, .one `Euler.Constants]
  allowNonModules := true
  leanOptions := standardOptions

/-- The original proofs of the steps of level 6 that the default proof replaced, in
`Euler/Original/`: the viscous correction by heat maximal regularity
(`Euler.Original.exists_global_gevrey_correction`), the three scalar arguments of sections 4.4 and
4.5 (`Euler.Original.exists_geometry`), and Lemma 3.2 with the forms that contain the pressure
Hessian (`Euler.Original.mean_grade_profile_bounds`,
`Euler.Original.transverse_corrector_time_bound`). After its name each theorem has the text of
the default theorem it is named after. The first two are also the propositions of the default
theorems. The two of Lemma 3.2 are the original statements: they are over the original budgets
`Euler.MeanPacketProvider.Budget` and `Euler.TransversePacketJoin.Budget`, which also bound
the derivatives of the pressure Hessian. The modules are those of the original steps that the
default proof changed or deleted, and the modules between them; they keep their declaration
names, so a module and the default module of its path cannot be imported together when they or
their imports declare a common name, which is so for 228 of the 229 such pairs. It is not a
default target: `lake build EulerOriginal`. -/
lean_lib EulerOriginal where
  roots := #[]
  globs := #[.submodules `Euler.Original]
  allowNonModules := true
  leanOptions := originalOptions

/-- The options of the library `EulerTorus`: `standardOptions` without three style linters. The
modules are those of the authors' proof, so they keep its line lengths and its raised heartbeat
limits, which carry no comments; and the authors' sources state no copyright holder, so the
headers have no copyright line in Mathlib's form (see NOTICE). -/
def torusOptions : Array LeanOption :=
  standardOptions ++ #[⟨`weak.linter.style.header, false⟩, ⟨`weak.linter.style.longLine, false⟩,
    ⟨`weak.linter.style.maxHeartbeats, false⟩]

/-- The unforced Euler blowup on the torus of Alpöge, Buckmaster and Coiculescu,
`TorusEuler.finiteTimeSingularity`, in `Euler/Torus/`: a smooth, odd, divergence-free periodic
velocity whose smooth Euler solution without a force has a finite maximal lifespan, with a bounded
velocity, a vorticity at the origin that tends to infinity and divergent time integrals of the sup
norms of the gradient and of the vorticity. `TorusEuler.auxiliaryTerminalSmoothness` adds the smooth
extension through the blowup time away from the origin. The library imports Mathlib,
`Questions.Euler` for the tags of its theorems and `Constants.Propagate` for the web of constants
(`Euler/Torus/Constants.lean`), and none of the modules of the libraries `Euler` and
`EulerBlowup`. Thirteen of its modules import a general lemma for their proofs only, so that no
other module sees it. Ten take it from five modules of PDEAtlas
(`PDE.Analysis.Calculus.FaaDiBrunoBounds`, `PDE.Analysis.Calculus.SmoothTransitionGlobalBounds`,
`PDE.Analysis.Calculus.SpaceTime.TimeFirst`, `PDE.Analysis.Scalar.ElementaryBounds`,
`PDE.Analysis.MeasureTheory.LpNorm`),
`Euler/Torus/Amplification/MovingCoordinateWaveVector.lean` takes it from `Core.Algebra.AbsDiv`,
and `Euler/Torus/Amplification/AmplitudeStrainError.lean` and
`Euler/Torus/Launch/FirstWaveInitialization.lean` take it from `Core.Geometry.LineReflection`. -/
@[default_target] lean_lib EulerTorus where
  roots := #[]
  globs := #[.submodules `Euler.Torus]
  leanOptions := torusOptions

/-- The options of the libraries `BoussinesqWholePlane` and `BoussinesqHalfPlane`:
`standardOptions` with two style linters off and a larger default heartbeat limit. The modules come
from the contributor's developments, so they keep their spacing around operators
(`linter.style.whitespace`), and with the docstrings that were added here several of them are longer
than 1,500 lines (`linter.style.longFile`). Many proofs of the constructions need more than the
default 200,000 heartbeats. -/
def wholePlaneOptions : Array LeanOption :=
  standardOptions ++ #[⟨`weak.linter.style.whitespace, false⟩, ⟨`weak.linter.style.longFile, .ofNat 0⟩,
    ⟨`maxHeartbeats, .ofNat 800000⟩]

-- Unforced inviscid Boussinesq on the whole plane (boussinesq-2d-open).
/-- Blowup from smooth data of finite energy for the unforced, inviscid 2D Boussinesq equations on
the whole plane, in `BoussinesqWholePlane/`: the scalar theorem with uniqueness and maximal time,
`BoussinesqWholePlane.finite_time_blowup`, its Euclidean corollary
`BoussinesqWholePlane.unforced_blowup` and the same corollary for the solution class of PDEAtlas,
`BoussinesqWholePlane.pdeAtlas_blowup`. -/
@[default_target] lean_lib BoussinesqWholePlane where
  roots := #[]
  globs := #[.submodules `BoussinesqWholePlane]
  allowNonModules := true
  leanOptions := wholePlaneOptions

-- Unforced inviscid Boussinesq in the upper half-plane, from one symmetric datum.
/-- Blowup from one smooth, compactly supported, symmetric datum for the unforced, inviscid 2D
Boussinesq equations in the upper half-plane, in `BoussinesqHalfPlane/`:
`BoussinesqHalfPlane.finiteTimeBlowup`, a proof of the proposition
`Boussinesq.BoundaryBlowup.FiniteTimeBlowup`, and `BoussinesqHalfPlane.unforced_blowup`, the same
statement over Mathlib. The solution is the restriction of a reflected whole-plane solution. The
library uses the constructions of `BoussinesqWholePlane` and has the same options. -/
@[default_target] lean_lib BoussinesqHalfPlane where
  roots := #[]
  globs := #[.submodules `BoussinesqHalfPlane]
  allowNonModules := true
  leanOptions := wholePlaneOptions

-- Level 6.5: the inviscid, unforced 2D Boussinesq equations in the upper half-plane with
-- horizontal reflection symmetry, and the inviscid, unforced 3D axisymmetric Euler equations
-- with swirl in a periodic cylinder with a solid wall and axial reflection symmetry. Both are
-- default targets. Their outlines tag the theorems of their steps with the attribute `answers` of
-- `Questions/`. The local theory of a transport system in the half-plane for a general velocity
-- law, which the Euler theorem uses, is in PDEAtlas (`PDE/Fluid/HalfPlaneSystem/`).
/-- Chen and Hou's conditional theorems for the inviscid, unforced 2D Boussinesq equations in the
upper half-plane, with vorticity odd and temperature even in the horizontal coordinate, in
`BoussinesqBlowup/Boundary/`. In `Outline.lean`, `blowupFromBounds`, `stabilityFromBounds`
and `finiteRankStabilityFromBounds` are Theorems 1, 3 and 4 as implications. `Statement.lean`
quantifies the computed profile, finite-rank data and budgets. It assumes the profile and data
specifications, Part II's velocity estimates and the numerical bounds. These use the authors'
code checks and stored data, as well as technical conditions. Eleven comparisons between physical
quantities and margins on cells, bins or pairs remain open. No profile is constructed here. -/
@[default_target] lean_lib BoussinesqBoundaryBlowup where
  roots := #[]
  globs := #[.submodules `BoussinesqBlowup.Boundary]
  needs := #[`@/BoussinesqBoundaryBlowup:SymLean.embeddedInputs]
  leanOptions := standardOptions

/-- Chen and Hou's conditional theorems for the inviscid, unforced 3D axisymmetric Euler equations
with swirl in a periodic cylinder with a solid wall, with initial swirl even and angular vorticity
odd in the axial coordinate, in `EulerBlowup/Boundary/`. The
theorems `blowupFromBounds` and `stabilityFromBounds` in `Outline.lean` are Theorems 2 and
5 as implications. They assume the planar profile and finite-rank specifications, Part II's
velocity estimates and the numerical bounds, including the authors' code checks, stored data
and eleven open physical margin comparisons. The additional cylinder hypothesis is positivity of
the profile's dilation rate. The library imports `BoussinesqBoundaryBlowup`, not `Euler`. -/
@[default_target] lean_lib EulerBoundaryBlowup where
  roots := #[]
  globs := #[.submodules `EulerBlowup.Boundary]
  leanOptions := standardOptions

-- Level 7: the forced Navier–Stokes equations.
/-- OpenAI's forced Navier–Stokes blowup, the Clay alternatives (C) and (D)
`NavierStokes.Comparator.navier_stokes_breakdown_R3` and `_periodic`, in `NavierStokes/` apart
from fourteen subfolders that are libraries of their own, `Nonuniqueness/` (level 8), `Unforced/`
(level 9), `Original/` and the eleven folders of further theorems on this blowup, and apart from
the file `NavierStokes/Nonuniqueness.lean`, which is the root module of level 8. -/
@[default_target] lean_lib NavierStokes where
  roots := #[]
  globs :=
    #[`Outline, `ProblemStatement].map (.one <| `NavierStokes ++ ·) ++
    #[`Actual, `Base, `Iteration, `Local, `Mean, `Profiles, `R3, `Torus, `Waves].map
      (.andSubmodules <| `NavierStokes ++ ·) ++
    #[`Analysis, `Comparator, `Periodic].map (.submodules <| `NavierStokes ++ ·)
  allowNonModules := true
  leanOptions := standardOptions

/-- The original proofs of the steps of level 7 that the default proof replaced, in
`NavierStokes/Original/`: the exponential tilt of Lemma C.1
(`NavierStokes.Original.family_joint_contDiffOn`) and the chart comparison of the whole correction
state, with the run invariant proved from it (`NavierStokes.Original.state_runInvariant`). After
its name each theorem has the text of the default theorem it is named after, and it is the original
statement: the first is about the original tilt `NavierStokes.TrueConeLoop.seedTilt`, the second
about the original `NavierStokes.PhysicalResidualNaturality.StateOn`, which compares seven fields
where the default one compares three. The modules are those of the original steps that the
default proof changed or deleted, and the modules between them; they keep their declaration
names, so they cannot be imported together with the default modules of the same paths, and
`NavierStokes.Original.Actual` cannot be imported together with the original modules of the tilt,
because it imports the default ones. It is not a default target:
`lake build NavierStokesOriginal`. -/
lean_lib NavierStokesOriginal where
  roots := #[]
  globs := #[.submodules `NavierStokes.Original]
  allowNonModules := true
  leanOptions := originalOptions

/-- Further theorems about the forced Navier–Stokes blowup of level 7, in
`NavierStokes/Robustness/`. None is a stability statement for the blowup.

The force of the stage fields with one waiting schedule
(`NavierStokesR3.exists_gapped_flow_force_not_gevrey`): for every `ν > 0` there is a cutoff
schedule `b` such that the stage fields of this proof of Theorem 1.1, with the pressure of the
construction, summed with `b` and rescaled by (10.22), have the properties of Theorem 1.1 for
some force, and every force for which they do is flat at `(1, 0)`, has norm at least
`√ν exp (-C n²)` at a point with `t < 1` of infinitely many bands `n`, is of Gevrey class `s`
near `(1, 0)` for no real `s` and is not real-analytic there, as a function of `(t, x)`. The
proof takes a schedule that waits between stages
(`NavierStokes.StageWindow.exists_gapped_candidate`: on a window of scales the force is the
residual of one uncut stage). The statement is for this one schedule, not for every schedule
that waits. It is not claimed that these fields are the witness that the proof of `breakdown`
takes. Nothing is proved about the force as a function of `x` alone, about another pressure or
about other constructions.

About the flow that this proof of Theorem 1.1 constructs (`NavierStokesR3.breakdown_refined`,
an existence statement for every `ν > 0`): its velocity and pressure vanish for
`t ≤ 1 - 2^(-5 × 10⁶⁹)`; all derivatives of its force vanish at the singular point; for `t` close
to `1` its velocity commutes with the rotations about the axis on a ball `‖x‖ < c √(1 - t)` and
equals `j (1 - t)^(-(1/2 + h)) e_z` at the origin. The number `5 × 10⁶⁹` is a lower bound that
the explicit constants of this proof force, in its normalization; it is not the time at which
the flow starts, and `c`, `j`, `h` are not computed.

For every flow with the properties of Theorem 1.1 and all `0 < T₁ < T₂ < 1` there is a smooth
force that equals the force until `T₁`, is built from the flow after `T₁` (it is not a cutoff of
the force) and has a global smooth solution, at rest from `T₂` on; for `ν > 0` every global
smooth solution of bounded energy for it has the same velocity
(`NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped`).

For every `ν > 0` and every flow with the properties of Theorem 1.1 at viscosity `ν`, the
equations at viscosity `ν` with its force have no global smooth solution of bounded energy from
rest (`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`); the default
library has this at viscosity one.

About the construction, at viscosity one: the first pulse band of this proof is at least
`5 × 10⁶⁹`; lower bounds, as formulas in constants that are not computed, for the normalized
primary pulses and for the term that their time cutoff leaves in the pulse equation; for every
stage `J` of the iteration and every large band `n` (how large depends on `J`) the radial
component of the residual of the uncut stage-`J` field differs by at least
`Q_n^(-(3/2 + 2h)) exp (-C n²)` between two angles at one time and radius on the plane `z = 0`,
where `Q_n = 2^(-n)` and `C` is the same for all stages
(`NavierStokes.StageOscillation.selected_physical_oscillation_ge`); and the residual of the base
flow alone, with its own pressure, lies between two positive multiples of `q^(-(3/2 + h))` on
circles that shrink to the singular point, for small `q`
(`NavierStokes.BaseForce.exists_planePoint_residual_bounds`, `tendsto_planePoint`). The paper
says in Section 2 that this residual is unbounded. For every pressure that is differentiable in
space the residual of the base velocity is at least a multiple of `q^(-(3/2 + h))` at a point of
each circle (`NavierStokes.BaseForce.exists_residual_ge_of_pressure`).

About perturbed fields and the pulse equation (none of this is a statement about the evolution of
a perturbed flow, and none is a stability statement): for the pulse equation of the first
harmonic and labels from some band on, a seed in the cone `|z₋| ≤ z₊`, `z₊ > 0` around the
growing direction, at a slot time at relative distance at least `c` before the middle of the
slot, has its growing component `z₊` multiplied by at least
`lowerFactor · exp (4 c² slowRate n²)` up to the middle; for every label and every nonzero
harmonic, over a slot time of relative length at most `c` before the middle the norm of no
solution grows by more than `upperFactor · exp (4 c² fastRate n²)`
(`NavierStokes.Amplification.selected_amplification`, `selected_norm_le`); for every label of
the selected construction, `λ₀` times the slot length is at least `10¹²⁶`
(`NavierStokes.SlotScale.selected_lam_mul_length_ge`); the averaged stress of two pulses with
amplitudes `a_j (1 + e_j)` is `T + H ((2 e_j + e_j²) y_j)`
(`NavierStokes.StressMargin.mulVec_perturbed`). For every `ν > 0` the flow that this proof
constructs has, for every `l > 1`, a compression by `l` with the properties of Theorem 1.1 at the
same viscosity, a force that is flat at the singular point and another amplitude at the origin
(`NavierStokesR3.breakdown_not_rigid`). For the flow `(u, p)` that this proof constructs: for
a perturbation `δ` of class `C²` that does not vanish at the singular point and a pressure
perturbation `ϖ` of class `C¹`, the norm of the momentum residual of `(u + δ, p + ϖ)` at
`(t, 0)` tends to infinity as `t ↑ 1` (`NavierStokesR3.breakdown_order_zero`);
with any pressure that is smooth on a cylinder `(T, 1) × B(0, ρ)` before the singular time, a
multiple `c(t) u` that solves the equations there with the same force, with a factor that is
differentiable on `(T, 1)` and has a nonzero limit at the singular time, has `c = 1` near the
singular time, and a multiple with a factor that is smooth and not zero at the singular time,
whose force is smooth at the singular point, has `c - 1` flat there
(`NavierStokesR3.breakdown_scalar_curl`). At viscosity one, let `(u, p)` be regular for
`0 < t < 1` with a residual that is bounded at the points with `0 < t < 1` near `(1, 0)`, as
every flow with the properties of Theorem 1.1 at viscosity one is, and let `u_B` be the base
velocity of the selected profile. Then for at most one `s ≠ 1` does some pressure that is
differentiable in space for `0 < t < 1` give `u_B + s (u - u_B)` a residual that is bounded at
those points (`NavierStokesR3.ResidualLine.selected_at_most_one`).

General theorems on flat functions and Gevrey classes, with a toy example. Separately, statements
about one rounded addition next to `1` in FloatLib's formats, for every precision, applied to
numbers of the construction; they are not statements about the flow. The modules import the
modules of `NavierStokes` and change none of them. -/
@[default_target] lean_lib NavierStokesRobustness where
  roots := #[]
  globs := #[.submodules `NavierStokes.Robustness]
  allowNonModules := true
  leanOptions := standardOptions

/-- What has to be loosened in the unforced Navier–Stokes problem to get a blowup theorem, in
`NavierStokes/Relax/`: theorems next to the forced blowup of level 7, one group for each
hypothesis that is loosened. None of them removes the force from Theorem 1.1, and none proves
that an unforced smooth flow of finite energy on `ℝ³` blows up. Every theorem is known
mathematics or elementary once the definitions are fixed.

The gap as an equivalence, in a class of smooth flows of bounded energy without support
conditions: an unforced blowup exists if and only if a blowup from rest exists whose smooth
force vanishes outside a time window before the singular time
(`NavierStokesR3.exists_unforced_blowup_iff`; for `ν > 0` no instance of either side is known).

Existence statements, proved with rescaled copies of one flow of Theorem 1.1: for each `ν > 0` and
each prescribed finite collection of mixed norms `L^p_t L^q_x` with `2/p + 3/q > 3` there is a flow
of Theorem 1.1 whose force is as small as wanted in these norms, at singular time one, while each
norm with `2/p + 3/q = 3` keeps its own value; a separate dilation gives the case `2/p + 3/q < 3`,
with the derivatives of the force up to a prescribed order, at a late singular time
(`NavierStokesR3.exists_small_force_supercritical`, `exists_force_critical`,
`exists_small_force_subcritical`). About every flow with the properties of Theorem 1.1: for `ν > 0`
and `0 ≤ T < 1` the remaining force minus any smooth gradient has no global smooth solution of
bounded energy from the velocity at time `T`, and the force is not a gradient on `[0, 1) × ℝ³`
(`NavierStokesR3.ProblemStatement.CandidateProperties.no_solution_later`, `force_not_gradient`);
near a singular point the flow is an unforced local singularity if and only if the force is a
gradient there (`CandidateProperties.localSingularity_iff`; no instance of either side is known);
for `ν ≥ 0` the force does positive work at some time before every time at which the flow is not at
rest; it has mean zero, and `∫ (xᵢ fⱼ + xⱼ fᵢ) = -2 ∫ uᵢ uⱼ - 2 δᵢⱼ ∫ p`
(`CandidateProperties.exists_work_pos_before`, `NavierStokesR3.CompactFlow.integral_force`,
`tensor_virial`).

Without force, with one hypothesis changed: Euler with the linear damping `κ u`, from the positive
multiples `c u₀` of the datum `u₀` of level 6: with `T*` the Euler lifespan of `u₀`, the lifespan in
the Sobolev class of that level is finite exactly when `κ T* < c`, and a global solution exists
otherwise (`Euler.exists_dampedEuler_family`); velocities of infinite energy, `u = M(t) x` and
`u = g(t)`, for every viscosity (`NavierStokesR3.LinearFlow.fromRest_blowup`, `miller_blowup`,
`NavierStokesR3.UniformFlow.ramp_blowup`). In model equations: the dyadic model with dissipation
degree below `1/3`, a conditional breakdown after Cheskidov with the criterion in the weight
`1 - 2α` (`NavierStokes.Dyadic.IsSolution.lt_lifespanBound`, `IsSolution.lt_lifespanBound_of_shell`,
`IsSolution.exists_shell_lt`, `exists_regular_of_index_ge`; with a force: the premises have the
instances `exists_forced_above_threshold`, and by `exists_stationary_above_threshold` the weight
condition cannot be weakened to `s ≥ 1/3`); the cheap Navier–Stokes equation of
Montgomery-Smith in Fourier variables (`NavierStokes.CheapNS.exists_datum_blowup_euclidean`); the
complex viscous Burgers equation (`NavierStokes.ComplexBurgers.exists_blowup`). The modules import
modules of `NavierStokes`, `NavierStokesRobustness` and `Euler` and change none of them. -/
@[default_target] lean_lib NavierStokesRelax where
  roots := #[]
  globs := #[.submodules `NavierStokes.Relax]
  allowNonModules := true
  leanOptions := standardOptions

/-- Quantitative theorems about the forced Navier–Stokes blowup of level 7, in
`NavierStokes/Quantitative/`: statements in the parameters of the construction (the exponent `h`,
the number of correction cycles, the common bound `M`, the bands, the cutoff schedule). None is
a stability statement for the blowup.

The main theorem (`NavierStokesR3.breakdown_quantitative`) names its fields. There is a constant
`C ≥ 1` such that for every natural number `lower` and every gap function `G` there is a schedule
`a` of cutoff scales with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` for which, at
every viscosity `ν > 0`, the compact fields of the stages of the proof of Theorem 1.1, summed with
`a` and rescaled to viscosity `ν`, have the properties of Theorem 1.1 with some force, and every
force that gives them these properties has no global smooth solution of bounded energy from rest and
the following properties: those of `NavierStokesR3.breakdown_refined`; fields that vanish until
`1 / a₀` before the singular time, with `a₀ > 2^(5 × 10⁶⁹)`; a Reynolds number at the axis equal to
`j (1 - t)^(-h)` for `t < 1` close to `1`, with `(1 - t)^(-h) ≥ 10⁵⁵⁸` at every time `t < 1` at
which the velocity is not zero somewhere (no explicit positive lower bound for `j` is known); for
`t < 1` close to `1`, a velocity of norm at least `c (1 - t)^(-(1/2 + h))` on a set of volume at
least `V (1 - t)^(3/2 - h)`, with `c, V > 0`, so that its `L³` norm tends to infinity; a force whose
radial component differs between two angles, at one time and one radius of the band on the plane
`z = 0`, by at least `√ν exp (-C n²)` in the residual unit of the band, in every band `n` with
`3 a₀ < 2^(n+1)` (these bands have `n > 5 × 10⁶⁹`); hence a force
that, as a function of `(t, x)` near the singular point, is in no Gevrey class, and on every ball
around the singular point every bound for its derivatives of order `m` is at least
`m! C₀⁻ᵐ exp (κ m² - A / 4)` for all large `m`, for every `A > C + 1`, with `C₀ > 0` and a `κ > 0`
that depends on `A`; and a velocity that, for `t < 1` close to `1`, is not analytic on any ball
around the origin of radius greater than `√(2 K) √(ν (1 - t))`, with a constant `K > 0` of the
profile (`NavierStokes.AnalyticCore.swirlThreshold`) that does not depend on `ν` or the schedule.
The clauses about the force are for these fields, with the pressure of the construction: as a bare
existence statement the oscillation of the force and what follows from it could be met by a change
of pressure, and nothing is proved for the same velocity with another pressure or about the curl of
the force. The oscillation holds for every admitted schedule with `γ a_J ≤ a_(J+1)` for a ratio
`γ > 2` and each scale above a threshold of its stage
(`NavierStokes.GappedFlow.exists_oscillation_of_gaps`); the thresholds are not recorded in the main
theorem. For the norms of the velocity only lower bounds are proved; the one upper bound is the
energy bound of Theorem 1.1.

About the construction, above its geometric threshold: after `J` correction cycles the residual of
the uncut stage field is at most `C q^(h J / 10 - (3/2 + 13 h / 10)) (1 + |log q|)^k` near the
singular point, before time one, an exponent that is positive exactly for `J > 15 / h + 13`
(`NavierStokes.StageResidual`); its derivatives of order `m`, jointly in `(t, x)`, are at most
`C q^(h J / 10 - (5/2 + 13 h / 10) - m (m + 2 + 2 h))`, the rate of the library with its loss
evaluated (a loss that is quadratic in the order, not the loss (9.19) of the paper), so the
derivatives of every order `m ≤ M` tend to zero at the singular point when
`J > (25 + 10 M (M + 2)) / h + 13 + 20 M`; these are upper bounds and sufficient numbers of cycles,
and no lower bound of power type for a stage residual is proved. Every pulse band of the selected
construction has slow scale at least `3.2 × 10¹³⁹`, carrier frequency at least `10²⁷⁹` and
`1/ε ≥ 10⁵⁵⁸` (`NavierStokes.BandScales`); these are lower bounds for parameters of this proof. The
stage sum cut after `J` cycles is, for every positive, strictly increasing schedule of natural
cutoff scales with `1 / a_j < q_big` and before the singular time, a flow with the same velocity at
the origin for times sufficiently close to one, whose residual has that upper bound near the
singular point and oscillates in the angle in every large band (`NavierStokes.TruncatedFlow`); for
some `T₀ < 1`, `ρ₀ > 0` and every `p ≥ 0` the iterated lower integral of the `p`-th power of that
residual, over `‖x‖ ≤ ρ₀` and then over `T₀ < t < 1`, is finite if
`p (3/2 + 13 h / 10 - h J / 10) < 5/2 - h`, and for `p > 0` the residual is then in `L^p` of such a
cylinder for the Lebesgue measure of space-time; for `p = 5/3` this holds if `J ≥ 20` (a sufficient
condition from the upper bound; membership in `L^(5/3)` is not decided for `J ≤ 19`); the
requirements of Theorem 1.1 on the force and an energy bound are not established for it. The count
behind these moments is proved once, for any field that is bounded by a power of the similarity
scale and of its logarithm in the cone `r² / (2 q) ≤ X_b` and is bounded beyond the cone
(`NavierStokes.ScaleMoments`), and applies to the residual of every stage and of the base flow. At
viscosity one, on a full true cone (the profile of the construction has one), the residual of the
base flow alone, with its own pressure, is at least `c q^(-(3/2 + h))` on a region, so the iterated
lower integral of its `p`-th power, over space and then over the times before the singular time, is
infinite for `p ≥ (5/2 - h) / (3/2 + h)`, a number below `5/3` (`NavierStokes.ForceClass`). Over
small cylinders `T < t < 1`, `‖x‖ ≤ ρ` near the singular point it is finite for
`0 ≤ p < (5/2 - h) / (3/2 + h)`, for every base flow whose residual is bounded beyond the cone,
without a full true cone; so for the profile of the construction and `p ≥ 0` it is finite if and
only if `p < (5/2 - h) / (3/2 + h)`, and for `p > 0` this residual is in `L^p` of such a cylinder,
for the Lebesgue measure of space-time, if and only if `p < (5/2 - h) / (3/2 + h)`
(`NavierStokes.ForceThreshold`).

About every flow with the properties of Theorem 1.1: adding a smooth divergence-free
perturbation with compact support strictly between the initial and the singular time, and
rebuilding the force, gives again such a flow; for `ν > 0` the rebuilt force has no global
smooth solution of bounded energy from rest, different perturbations give different forces, and
for every `n` there is an affine family of such flows of dimension `n` with pairwise different
forces (`NavierStokes/Quantitative/Family.lean`). No neighbourhood result is proved. One step of
the theorem of Constantin, Ignatova and Vicol, the identity theorem for an analytic velocity
with an axisymmetric core (`NavierStokes.AnalyticCore`), as a conditional statement: for the
flows built here its hypothesis fails, at late times, on every ball around the origin of radius
greater than `√(2 K) √(ν (1 - t))`. Their theorem itself is not proved.

The modules import the modules of `NavierStokes` and `NavierStokesRobustness`. Three statements
of those libraries were generalized for them, with every earlier statement kept as a corollary:
the schedule lemma of the default library (a lower bound and a gap function for the cutoff
scales), the good points of `NavierStokes/Robustness` (the slow time of the point can be
prescribed in `(1/2, 2)` up to any `μ > 0`, from a band on that depends on the prescribed slow
time and on `μ`), and the comparison (5.43) of `NavierStokes/Robustness/StressForce.lean` (one
constant on the closed annulus, in `NavierStokes/Robustness/StressComparison.lean` and
`StressForce.lean`). `NavierStokes/Robustness/Breakdown.lean` holds the statement that, at every
positive viscosity, the force of fields with the properties of Theorem 1.1 has no global smooth
solution from rest with uniformly bounded kinetic energy. -/
@[default_target] lean_lib NavierStokesQuantitative where
  roots := #[]
  globs := #[.submodules `NavierStokes.Quantitative]
  allowNonModules := true
  leanOptions := standardOptions

/-- Statements of Lei and Ren (*Finite-Time Blowup for Navier-Stokes with Smooth Forcing*, Part I,
arXiv:2609.35406v3, and Part II, arXiv:2611.06869) for the objects of `NavierStokes`, in
`NavierStokes/LeiRen/`: explicit cutoff parameters and bounds for the linear model of the inner
core; an exit margin `29/10` for the entrance profiles of the default library under cutoff,
scale and normalization hypotheses, not identified with the profile that the construction
selects; on a full true cone and at small scales, the cone of the complete stress and shear of
the base flow; the speed read on circles in the heat exterior; the base expansion cut after a
finite order; an explicit slot radius; the small-divisor constant; and the jet estimate for the
torus inverse with four more derivatives of the source. The hypotheses of each statement, and
what is not proved, are in `NavierStokes/LeiRen/README.md`. The modules import the modules of
`NavierStokes`, `NavierStokesRobustness` and `NavierStokesQuantitative` and change none of
them. -/
@[default_target] lean_lib NavierStokesLeiRen where
  roots := #[]
  globs := #[.submodules `NavierStokes.LeiRen]
  allowNonModules := true
  leanOptions := standardOptions

/-- A priori estimates for the forced Navier–Stokes equations on `ℝ³`, in
`NavierStokes/Regularity/`, and necessary bounds for the force of every flow with the properties
of Theorem 1.1. For such a flow at a viscosity `ν > 0`, with `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and
`F₂² = ∫₀¹ ‖f(t)‖₂² dt` (norms in `L²(ℝ³)`): `ν⁵ < 36 F₁² F₂²`, that is
`‖f‖_{L¹(0,1;L²)} ‖f‖_{L²(0,1;L²)} > ν^(5/2) / 6`, for every admissible force of the velocity
(`NavierStokesR3.Regularity.candidate_force_product_gt`, `candidate_force_product_gt_gauge`).
Hence `F₂² > ν^(5/2) / 6` (`candidate_forceL2Sq_gt`). With the singular time `T` in place of one
(`NavierStokesR3.BlowupAt ν T`, every `T > 0`): `ν⁵ < 36 (∫₀ᵀ ‖f‖₂)² ∫₀ᵀ ‖f‖₂²` and
`ν⁵ < 36 T (∫₀ᵀ ‖f‖₂²)²`, that is `‖f‖_{L²(0,T;L²)} > ν^(5/4) T^(-1/4) / √6`
(`blowupAt_force_product_gt`, `blowupAt_forceL2Sq_gt`); the product of the two norms over the
lifetime is invariant under the parabolic dilation of forces (`force_product_dilate`). The
Dirichlet energy `Y = ∑ᵢ ∫ ‖∂ᵢu‖²` of every flow of Theorem 1.1 tends to infinity as `t ↑ 1`,
with a lower bound of order `(1 - t)^(-1/3)` for `Y(t) + (2/ν) ∫ₜ¹ ‖f‖₂²` (Leray's bound for the
unforced equations has the exponent `1/2` for `Y`; `candidate_dissipation_tendsto`,
`candidate_dissipation_rate`). The statements hold for every flow with these properties and use
none of the construction of level 7. Read forwards: fix `ν > 0` and common bounds `F`, `G`, `D`
with `823543 (F G)² < 864 ν¹⁰`; one constant bounds the speed, before time one, of every smooth
flow from rest on `[0, 1)` with all velocity slices in one compact set and a force that is smooth
with compact support on space-time (`RestFlow`) for which `F₁² ≤ F`, `F₂² ≤ G` and
`∫₀¹ ∑ᵢ ∫ ‖∂ᵢf‖² ≤ D` (`exists_norm_le_of_small`); no solution is constructed, and the fluid at
rest is the only instance exhibited with the smallness premise.

They rest on a priori estimates on a time slab (`NavierStokes/Regularity/Enstrophy.lean`), for a
smooth velocity and pressure with all velocity slices supported in one compact set, with
incompressibility and the equation at the interior time considered. The balance of the Dirichlet
energy assumes a continuous force slice; the inequality
`Y' + ν ∫ ‖Δu‖² ≤ (7⁷/(2⁹ 3³)) ν⁻⁷ ‖u‖₂² Y⁴ + (2/ν) ‖f‖₂²` also assumes `ν > 0` and an `L²` force
slice (it is quartic in `Y`; the classical enstrophy inequality is cubic). The balance for
`∫ ‖Δu‖²` assumes a `C¹` force slice; its inequality also assumes `ν > 0` and `L²` first spatial
derivatives of the force. The proofs use Ladyzhenskaya's inequality with constant one for
compactly supported `C¹` maps into an inner product space (`Ladyzhenskaya.lean`, from the line
bound of PDEAtlas) and Morrey's inequality of PDEAtlas. This is known mathematics (classical a
priori estimates), formalized; `‖f‖²_{L^(4/3) L²} ≤ F₁ F₂` (on paper) relates the product to a
critical norm of the force, and no
small-force existence theorem is proved or compared. The constants are not optimal. The modules
import modules of `NavierStokes` and `NavierStokesRelax` and change none of them. -/
@[default_target] lean_lib NavierStokesRegularity where
  roots := #[]
  globs := #[.submodules `NavierStokes.Regularity]
  allowNonModules := true
  leanOptions := standardOptions

/-- The curl of the force of the flows of the construction of Theorem 1.1 with a cutoff schedule
with gaps, for every pressure, in `NavierStokes/ForceCurl/`. The velocity is named:
`NavierStokes.StageWindow.velocity B N0 hN a`, the compact velocity formed from the stages of the
proof of Theorem 1.1 with the cutoff scales `a`, for the budget `B` and a threshold `N0` above
the geometric threshold. The schedule satisfies gap hypotheses: its fields have the properties
of Theorem 1.1 at viscosity one with a force flat at `(1, 0)` (`NavierStokes.GappedFlow.Flow`),
there is one ratio `γ > 2` with `γ a_J ≤ a_(J+1)`, and each scale lies above a threshold of its
stage, which depends on `γ` and is not evaluated. These hypotheses have not been established for
the schedule that the proof of `NavierStokesR3.breakdown` selects; nothing is proved for its
fields. For every positive viscosity `ν` and EVERY pressure, force and compact set that give the
velocity, rescaled to `ν`, the properties of Theorem 1.1 at viscosity `ν`: the spatial curl of
the force is bounded below by `Q_n^(-(2 + 2h)) exp (-C n²)` at one point with `0 < t < 1` of
every band `n` with `3 a₀ < 2^(n+1)` (these have `n > 5 × 10⁶⁹`; the right-hand side tends to
zero as `n` grows, because `exp (-C n²)` decays faster than every fixed power of `Q_n`: this is
a quantitative nonvanishing bound, not amplitude growth), it is flat at the singular point
`(1, 0)`, and the curl and the force are of no Gevrey class near `(1, 0)` and not real-analytic
there, as functions of `(t, x)`; for every `A > C` and every radius `ρ > 0`, every
uniform bound for the derivatives of order `m` of the curl on the ball of radius `ρ` around
`(1, 0)` is at least `m! C₀⁻ᵐ exp (κ m² - A / 4)` for all sufficiently large `m`
(`GappedFlow.DerivativeGrowth`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and
`κ = ((1/2 - h) log 2)² / (4 A)`); for every radius `r > 0` and every pressure whose spatial
slices are `C²` on the backward parabolic cylinder of radius `r` below `(1, 0)`, the residual at
viscosity `ν` of the rescaled velocity with that pressure is not zero at a point of the cylinder
(so no admissible force vanishes there); and hence with any pressure and any radius the rescaled
velocity is not an unforced local singularity at viscosity `ν` on a backward parabolic cylinder
below `(1, 0)` (`NavierStokesR3.Reduction.LocalSingularity`). All of this is one theorem,
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` (at viscosity one without the rescaling:
`exists_not_gevreyAt_of_gaps_one`; schedules with these properties exist: `exists_flow_curl`,
and `selected_exists_flow_curl` gives one schedule with the curl conclusions for every
admissible pressure and with the conclusions of `NavierStokesR3.breakdown_quantitative` for
the pressure of the construction). The curl of the force at times before one does not depend on
the pressure (`spatialCurl_eq_of_candidate`), so these are statements about the velocity. The
lower bound comes from the oscillation of the curl of the residual of every stage in the angle
at good points of the chart (`exists_goodPoint_curl_oscillation_ge`). For the stage sums cut
after `J` correction cycles (`NavierStokes.TruncatedFlow`) no gap is needed, because the force of
the cut flow below its last cutoff is the residual of an uncut stage: for every schedule, every
`J`, every `ν > 0` and every pressure with `C²` spatial slices before time one, the spatial curl
of the residual of the rescaled cut velocity with that pressure is at least
`Q_n^(-(2 + 2h)) exp (-C n²)` at one point of the plane `z = 0` with `0 < t < 1` of every band
`n ≥ N(J)` with `4 a_J ≤ 2ⁿ`, and for no pressure with `C²` spatial slices on a backward
parabolic cylinder of positive radius below `(1, 0)` does the rescaled cut velocity solve the
unforced equations on that cylinder (`exists_curl_ge_truncated_viscosity`,
`exists_residual_ne_zero_truncated_viscosity`). These statements are the bound for the uncut
stages read below the last cutoff, with no new estimate; the cut flows are not shown to be flows
of Theorem 1.1, and nothing follows for the full stage sum of a schedule without gaps.

The regularity theorems of Constantin, Ignatova and Vicol (arXiv:2609.20803), of Giménez
(doi:10.5281/zenodo.23021281, Corollaries 3 and 4) and of Ingimarson, Kukavica and Xu
(arXiv:2610.25531) give two qualitative exclusions for flows that satisfy their hypotheses: the
force is not real-analytic, and its curl vanishes on no cylinder at the singular point. Whether
those hypotheses hold for this velocity has not been checked (the anisotropic bounds are not a
Lean theorem for it); here both exclusions are corollaries of the lower bound and use neither
paper. The criterion that a flat function with lower bounds `exp (-C l²)` on the bands is of no
Gevrey class is Remark 5.3 of Giménez, doi:10.5281/zenodo.22925482, which leaves the lower bound
open. This folder adds the lower bound for the curl and, from it, the exclusion of every Gevrey
class for every pressure. It extends the bound of `NavierStokes.GappedFlow` for the pressure of
the construction, and is one result with it. The modules import modules of `NavierStokes`,
`NavierStokesRobustness`, `NavierStokesQuantitative` and `NavierStokesRelax` and change none of
them. -/
@[default_target] lean_lib NavierStokesForceCurl where
  roots := #[]
  globs := #[.submodules `NavierStokes.ForceCurl]
  allowNonModules := true
  leanOptions := standardOptions

/-- The unforced Euler blowup of level 6 against a dissipation, in `NavierStokes/Hypo/`: scale
comparisons for the construction (the linear damping of a Fourier mode at the wavenumbers that
the packets have at time zero, against the scales (5.3)), the amplitude equation of a packet
with a damping (an ordinary differential equation, the leading model of a packet: no theorem
ties it to a solution of a dissipative equation),
comparison estimates for the solutions of `∂ₜu + (u · ∇)u + ∇p = -ν 𝓛u` with an abstract
dissipation operator `𝓛` that are given on an interval (instances: the damping, `-Δ`, jump
operators, the unnormalized fractional Laplacian as a singular integral, which on the smooth
fields is the Fourier multiplier with a positive constant times `|ξ|^{2s}`), the Euler solutions of
the data near a datum with a finite lifespan, the Euler flow with a damping `κ` as a reference
and, for solutions that are given on an interval, the fractional Laplacian of small order as a
perturbation of the damping (with the coefficient of the symbol `(2π|ξ|)^{2s}` in a fixed window
around `κ`). The modules do not construct a solution
of an equation with a dissipation of positive order and `ν > 0`, and no theorem proves that a
solution of such an equation blows up. For the damping, of order zero, a datum with a finite
Euler lifespan `T*` and `0 ≤ κ`, `κ T* < 1`: a change of time and of amplitude turns the Euler
solutions from the datum into solutions of the damped equation, their gradients exceed every
bound before the time `T_κ = Euler.dampedTime κ T*`, and no solution from the datum exists on
`[0, T_κ]`. `NavierStokes/Hypo/README.md` lists the statements and what is not
proved. The modules import modules of `Euler`, `NavierStokes/Relax/DampedEuler.lean`, Mathlib and
the PDE library, and change none of them. -/
@[default_target] lean_lib NavierStokesHypo where
  roots := #[]
  globs := #[.submodules `NavierStokes.Hypo]
  allowNonModules := true
  leanOptions := standardOptions

/-- The thought experiments about the forced Navier–Stokes blowup of level 7, checked: theorems
and certified numbers for the effects of changing one thing in the construction or in the
statement (the arithmetic precision, the pulse bands and the correction cycles that are kept, an
analytic or absent force, a changed force, the depth of the first band, the size of the force),
in `NavierStokes/Experiments/`. The rounding, band, cycle and scaling results are families with
their parameters as variables and the numbers of the experiments as corollaries. Other effects
remain models, conditional claims or open questions. No theorem here is a stability statement for
the blowup, and none is a statement about a computation of the flow. The modules import modules of
`NavierStokes`, `NavierStokesRobustness`, `NavierStokesRelax`, `NavierStokesQuantitative`,
`NavierStokesLeiRen`, `NavierStokesRegularity`, `NavierStokesForceCurl` and, for one lemma on
analytic functions with compact support, `NavierStokesAnalyticForce`, and change none of them.
The statements are listed in `NavierStokes/Experiments/README.md`. -/
@[default_target] lean_lib NavierStokesExperiments where
  roots := #[]
  globs := #[.submodules `NavierStokes.Experiments]
  allowNonModules := true
  leanOptions := standardOptions

/-- A force that is real-analytic in space before the singular time, for the forced
Navier–Stokes blowup of level 7, in `NavierStokes/AnalyticForce/`. The proofs use standard
arguments (approximation by Gaussian averages with a partition of unity in time, the comparison
argument of the paper, potentials). Whether the packaged statement has appeared before is not
established, and no claim of priority is made. For every viscosity `ν > 0` there are a
smooth flow of bounded energy from rest that blows up at time one and a force, smooth on
space-time, with the force condition of the Clay statement and without a global smooth solution
of uniformly bounded energy from rest, such that velocity, pressure and force are real-analytic
in space at every time `0 < t < 1`, with bounds `M k! r^(-k)` for the derivatives in space of
every order `k` that are uniform for `a ≤ t ≤ b` and `‖x‖ ≤ R`, for all `0 < a`, `b < 1` and `R`
(`NavierStokes.AnalyticForce.breakdown_analytic`, `AnalyticBlowup`). The compact supports of
Theorem 1.1 are given up: no fields have both these properties and the properties of
Theorem 1.1 (`not_analyticBlowup_of_candidate`). The theorem is existential. Its proof takes a
companion of a flow of Theorem 1.1: velocity and pressure are changed on time slabs to Gaussian
averages in space, and the force is the residual of the new fields. Every flow with the
properties of Theorem 1.1 has such a companion whose velocity and pressure differ from the
original ones by at most a prescribed positive continuous function of time, and for each order
also in the weighted derivatives up to that order at the times close enough to the ends of the
time interval (`exists_analyticCompanion`); the forces are not compared in size. For the base
flow with `NavierStokesR3.RefinedProperties` that `breakdown_companion` selects, a companion
can be chosen for each prescribed error. It keeps the blowup of the velocity at the origin and
the flatness of the force at the point `(1, 0)` of that flow, and its defect of axisymmetry on
the core is bounded above by the prescribed error; that the defect is not zero is not proved
(`breakdown_companion`, `breakdown_analytic_core`). No analyticity is asserted in time or
at the times `t ≥ 1`, and no bounds that are uniform up to time one. General results: uniform
Cauchy bounds for analytic maps into a Banach space on compact sets
(`exists_norm_iteratedFDeriv_le_of_isCompact`), and the comparison of Lemma 10.5 of the paper,
for `ν > 0` and `T > 0` on `[0, T] × ℝ³`, for two smooth divergence-free flows of uniformly bounded
energy with the same force and initial velocity, one of them bounded with bounded gradient, with no
support condition (`uniqueness_on_Icc`, `velocity_eq_of_smoothBlowup`). Statements about the curl of
the force for all velocities and all pressures (`IsForce`), on top of the general facts about
the spatial curl of `NavierStokesForceCurl`: if the spatial curl of one force of a velocity is
flat at `(1, 0)` and another force of that velocity is real-analytic at `(1, 0)` as a function
of `(t, x)`, the spatial curl of both vanishes near `(1, 0)` before time one
(`spatialCurl_eventuallyEq_zero_of_analyticAt`, `IsForce.spatialCurl_eq`); if at a time
`0 < t < 1` one force has a slice with compact support and another has a slice that is
real-analytic on `ℝ³`, the spatial curl of both vanishes at that time
(`IsForce.spatialCurl_eq_zero_of_analyticOnNhd`). No force of a flow of Theorem 1.1 that is
real-analytic at `(1, 0)` is exhibited, and no lower bound for a curl is proved in this folder;
such a force would make the velocity of a flow with a singular origin and a flat force, with a
changed pressure, an unforced local singularity (`localSingularity_of_analyticAt_of_refined`).
For the schedules that it covers, `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` excludes
such a force for every pressure that gives the velocity the properties of Theorem 1.1, and
excludes an unforced local singularity for every pressure; its corollary
`not_analyticAt_of_gaps` excludes, for the same schedules and every `ν > 0`, every force of the
rescaled velocity in the sense of `IsForce` (any smooth pressure, no support condition) that is
real-analytic at `(1, 0)` as a function of `(t, x)`. These results do not decide whether some
velocity with the properties of Theorem 1.1 has a force in the sense of `IsForce` that is
real-analytic at `(1, 0)`. The gap hypotheses have not been established for the flow that
`NavierStokesR3.breakdown_refined` selects, so these results do not settle that flow. The
module `NavierStokes.AnalyticForce.Relations` proves again, from the general statements of this
folder and without a second declaration (the command `recovers`), the statements of
`NavierStokes/ForceCurl/Gauge.lean` for two forces with the properties of Theorem 1.1, the
comparison of the paper for a reference flow with compact support (from `uniqueness_on_Icc`),
the second half of Theorem 1.1 and statement (C) of the Clay problem in the form of the
comparator; and it proves the clause on the analyticity of the force of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` as a corollary.
For every flow with the properties of Theorem 1.1 at `ν > 0` there is an open interval of times
inside `(0, 1)` at which no force of its velocity, for any smooth pressure, is real-analytic in
space on all of `ℝ³` (`exists_Ioo_not_analyticOnNhd_of_candidate`). The modules import modules
of the older libraries and of `NavierStokesForceCurl` and change none of them. -/
@[default_target] lean_lib NavierStokesAnalyticForce where
  roots := #[]
  globs := #[.submodules `NavierStokes.AnalyticForce]
  allowNonModules := true
  leanOptions := standardOptions

/-- For the forced Navier–Stokes blowup of level 7: relative upper bounds for the seed oscillation
and each fixed uncut finite stage against the base flow, a lower bound for the radial component of
the seed oscillation at one chart point of each large band, pointwise rounding brackets (every
radix, every precision and every round-to-nearest rule, in FloatLib's rounding model), underflow
of band scales and of the time left, aliasing in the phase variable, and the start time of named
cutoff velocities, in `NavierStokes/Precision/`. The modules import modules of
`NavierStokes`, `NavierStokesRobustness`, `NavierStokesQuantitative`, `NavierStokesLeiRen` and
`NavierStokesExperiments` and change none of them. See `NavierStokes/Precision/README.md`. -/
@[default_target] lean_lib NavierStokesPrecision where
  roots := #[]
  globs := #[.submodules `NavierStokes.Precision]
  allowNonModules := true
  leanOptions := standardOptions

/-- Self-similarity of the forced Navier–Stokes blowup of `NavierStokes`, in
`NavierStokes/SelfSimilar/`: which exponents a self-similar form of a field can have (read from
exact laws at the origin and along a ray), the pieces of the flow of the construction that are
exactly self-similar, the statement that this flow is self-similar on no cylinder around the
singular point, and what the momentum equation asks of an exactly self-similar pair. The modules
import the modules of `NavierStokes`, `NavierStokesRobustness`, `NavierStokesQuantitative` and
`NavierStokesLeiRen` and change none of them. See `NavierStokes/SelfSimilar/README.md`. -/
@[default_target] lean_lib NavierStokesSelfSimilar where
  roots := #[]
  globs := #[.submodules `NavierStokes.SelfSimilar]
  allowNonModules := true
  leanOptions := standardOptions

-- Level 9: the Navier–Stokes equations without a force, conditional on a certificate that is not
-- released.
/-- The options of the library `NavierStokesUnforced`, which are those of the authors' package: no
auto-bound implicit variables, and depth 3 for instance problems that wait for one another. -/
def unforcedOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

/-- The Navier–Stokes blowup without a force of Alpöge and Buckmaster, as far as Lean proves it, in
`NavierStokes/Unforced/`. Every headline theorem is an implication. `Breakdown.breakdown_on_space`
and `Breakdown.breakdown_on_torus` derive from a profile, for every viscosity, smooth data on `ℝ³`
(compactly supported) without a global smooth solution of bounded energy, and smooth periodic data
without a global smooth solution with periodic velocity. A profile is a nonzero smooth solution
of the self-similar equations that is periodic in time up to an isometry and decays.
`Breakdown.certificate_orbit` and `Breakdown.extended_certificate_orbit` derive a weak profile
from a certificate, and `Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition`
derives both conclusions from data that satisfy the fifteen conditions of a cell system. No
certificate and no data are in the repository: the certificate of the paper is not released, so
no theorem here says that the equations blow up. The statement files are in
`ComparatorChallenges/NavierStokesUnforced/`, and `NavierStokes.Unforced.Solution` proves them.
The modules are the authors' modules, ported from Lean v4.33.1 to the module system of
Lean v4.36.0; their declarations keep the namespace `Breakdown`. The lemmas of the package whose
statements name no object of the construction are in PDEAtlas, in 42 modules of `PDE/Analysis/` and
the namespace `PDE.Analysis`; the modules that use them open that namespace. -/
@[default_target] lean_lib NavierStokesUnforced where
  roots := #[]
  globs := #[.submodules `NavierStokes.Unforced]
  allowNonModules := true
  leanOptions := unforcedOptions

-- Level 8: the nonuniqueness of the Navier–Stokes equations.
/-- The Navier–Stokes nonuniqueness of Hou, Wang and Yang, `NavierStokes.nonuniqueness`, in
`NavierStokes/Nonuniqueness/` apart from the subfolder `Exact/`, whose data are a library of their
own, with the location of the unstable eigenvalue. Its certificates embed their data with
`include_str` and read their literals from `NavierStokes/Nonuniqueness/Data/` with `precomputed%`.
The globs name the modules and folders of the level one by one, so that a module below `Exact/`
is not a module of this library and the files it embeds do not enter the traces of this one. Its
certificates take most of the time of a build of every level, so it is not a default target:
`lake build NavierStokesNonuniqueness`. -/
lean_lib NavierStokesNonuniqueness where
  roots := #[]
  globs :=
    #[.one `NavierStokes.Nonuniqueness, .andSubmodules `NavierStokes.Nonuniqueness.Statement] ++
    #[`Constants, `EndpointIntegrability, `ExactProfile, `Precomputed, `ProfilePerturbation,
      `SmoothExactProfile, `TerminalRegularity, `LerayHopfFamily, `UnstableCorrection].map
      (.one <| `NavierStokes.Nonuniqueness ++ ·) ++
    #[`Analysis, `Ball, `Correction, `Determinant, `Eigenvalue, `EvenResidual, `Profile].map
      (.submodules <| `NavierStokes.Nonuniqueness ++ ·)
  needs := #[`@/NavierStokesNonuniqueness:SymLean.embeddedInputs,
    `@/NavierStokesNonuniqueness:BlowupZoo.precomputedInputs]
  moreLeanArgs := certificateLibArgs

/-- The data of November 2026 of Hou, Wang and Yang as exact binary64 words, in
`NavierStokes/Nonuniqueness/Exact/Data/`: the profile, the eigenpair, the auxiliary field, the
compensation matrix, the ball eigenpairs and the 18 even and 25 odd inverse trial fields that the
computation of arXiv:2509.25116v3 reads (the authors' repository at commit `1e20aa4`), 9,411,269
numbers in 194 tables. Every table is a text file of one word per line next to the module that
embeds it with `pinned_hex%`, and the module has the length and the SHA-256 of the text. The
theorems read entries in the kernel and cover one example, the stored numbers; no residual and
no bound of the paper is proved here. The proof of level 8 does not import this library, and
this library imports none of its modules. It is not a default target:
`lake build NavierStokesNonuniquenessExactData`. -/
lean_lib NavierStokesNonuniquenessExactData where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.Exact.Data]
  needs := #[`@/NavierStokesNonuniquenessExactData:SymLean.embeddedInputs]
  moreLeanArgs := certificateLibArgs

/-- The certificate of (4.85) of arXiv:2509.25116v3 for the 18 even inverse fields of the November data,
in `NavierStokes/Nonuniqueness/ExactCert/Interaction/`: the interaction program of level 8 run on the
November fields, with 607 row checks in the kernel. Its modules read the data through the modules of
`NavierStokesNonuniquenessExactData` and embed no file of their own, so the library has no `needs`. The
folder is outside `NavierStokes/Nonuniqueness/Exact/`, so that no other library has these modules in
its glob: a module that two libraries cover is rebuilt when the build goes from one to the other, and
the embedded files of a family would enter the traces of the big library. Not a default target:
`lake build NavierStokesNonuniquenessExactCertInteraction`. -/
lean_lib NavierStokesNonuniquenessExactCertInteraction where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Interaction]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificate of (4.65) of arXiv:2509.25116v3 for the profile of the November data, in
`NavierStokes/Nonuniqueness/ExactCert/Residual/`: the exact rule of Section 7.1 on 1411 nodes in each
variable, as a row program that the kernel runs. Like the library above it reads the data through
`NavierStokesNonuniquenessExactData`, embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertResidual`. -/
lean_lib NavierStokesNonuniquenessExactCertResidual where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Residual]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificate of the matrix `A` of (6.6) of arXiv:2509.25116v3 for the compensation matrix of
the November data, in `NavierStokes/Nonuniqueness/ExactCert/Ball/`: level 8's block program on its
768 quadrature nodes, run on the November coefficients with the angular family `cos((2n+1)θ)` of
`Q₂₃`, with its checks in the kernel. Its modules read the data through
`NavierStokesNonuniquenessExactData` and compute their literals when they are elaborated, so the
library embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertBall`. -/
lean_lib NavierStokesNonuniquenessExactCertBall where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Ball]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of (4.74), (4.75) and (4.76) of arXiv:2509.25116v3 for the November data, in
`NavierStokes/Nonuniqueness/ExactCert/Capture/`: level 8's capture certificate (a packed `LDLᵀ`
factor of the deflated matrix of the test of p. 33 at a rational centre of the pairing matrix) run
on the certified entries of `NavierStokesNonuniquenessExactCertBall`, the stored eigenpairs of
`eig.mat` and the bounds `449/1000` and `445/1000`; a Gram certificate on the span of the
stored eigenvectors for the claim of p. 64 that the retained eigenvalues are at least `0.45`;
the Gram and residual tests of the stored eigenvectors for (4.76), as integer sums on the same
centre with the energies of `NavierStokesNonuniquenessExactCertBallNorms`; and one more vector
for each sector, with its quotient and its cross terms, for the next eigenvalue of p. 64 from
below. Its modules embed the two factors, the products, five small tables and the new vector of
each sector as text (`Data/`), so the library lists `SymLean.embeddedInputs`: a change of one of
these files rebuilds the library. Not a default target:
`lake build NavierStokesNonuniquenessExactCertCapture`. -/
lean_lib NavierStokesNonuniquenessExactCertCapture where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Capture]
  needs := #[`@/NavierStokesNonuniquenessExactCertCapture:SymLean.embeddedInputs]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The squared norms of the ball modes of arXiv:2509.25116v3 to the grid `2⁻⁶⁴`, in
`NavierStokes/Nonuniqueness/ExactCert/BallNorms/`: level 8's enclosure of the squared norm of a
Bessel field, evaluated on a root interval of half width `2⁻⁴⁸` (level 8: `2⁻³²`), for the diagonal
matrix `B` of (6.6). The two tables of each sector are computed when the modules are elaborated and
checked by the kernel, so the library embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertBallNorms`. -/
lean_lib NavierStokesNonuniquenessExactCertBallNorms where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.BallNorms]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of (4.66) to (4.69) of arXiv:2509.25116v3 for the eigenpair of the November
data, in `NavierStokes/Nonuniqueness/ExactCert/EigenResidual/`: the period rule on the orbits of
2009 nodes in `β` and 1411 nodes in `θ` for the residual of the linearized equation, as a row
program for the kernel, and two node tests on the variables of the same program for the pointwise
bounds of the eigenfunction and of its gradient. Like the two libraries above it reads the data
through `NavierStokesNonuniquenessExactData`, embeds no file and has no `needs`. The bound of the
residual is proved from the statement that the 2009 row checks pass (`Final.lean`). The row checks
are the 402 modules `Rows0` to `Rows401`, 17 hours of kernel time in five chains by their imports;
the node tests are the 127 modules `SupRows*` (1.7 hours) and the 127 modules `GradRows*` (3.3 to
3.8 hours); `Bound.lean` concludes (4.66) to (4.69) from them.
Not a default target: `lake build NavierStokesNonuniquenessExactCertEigenResidual`. -/
lean_lib NavierStokesNonuniquenessExactCertEigenResidual where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.EigenResidual]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of (4.70) and (4.72) of arXiv:2509.25116v3 for the compensation matrix of the
November data, in `NavierStokes/Nonuniqueness/ExactCert/Compensation/`: Section 7.4 on 32 radial bands
of the quarter square, for `Q / cos t` from below and for `Q` from above. The values of the six entries
and of their second derivatives at the nodes are exact integer sums on packed rows, tested by
Sylvester's criterion and by a comparison of Frobenius norms. Its modules read the coefficient rows of
`NavierStokesNonuniquenessExactCertBall` and compute their tables when they are elaborated, so the
library embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertCompensation`. -/
lean_lib NavierStokesNonuniquenessExactCertCompensation where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Compensation]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificate of (4.86) of arXiv:2509.25116v3 for the 18 even inverse fields of the November
data, in `NavierStokes/Nonuniqueness/ExactCert/Gradient/`: level 8's node test of the gradient
matrix, run on the rows of the fields at every node of a uniform grid, and the form of (7.2) for
the Euclidean norm of several trigonometric polynomials
(`PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_quadrant_grid`, staged; not in the paper). It reads
the data rows of the library of (4.85) and the trigonometric table of the library of (4.65),
embeds no file and has no `needs`. 260 modules of node tests: 19,526 s of module time for 258
of them, 3,377 s of wall time on eight cores, at most 4.2 GB for a process (measured). Not a
default target:
`lake build NavierStokesNonuniquenessExactCertGradient`. -/
lean_lib NavierStokesNonuniquenessExactCertGradient where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Gradient]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The matrix tests of (4.78), (4.81) and `Θ_s^v` of arXiv:2509.25116v3 for the 25 odd
fields of the November data, in `NavierStokes/Nonuniqueness/ExactCert/OddMatrix/`: centres and
radii of the enclosures of the Gram matrices, the tests of Remark 8 on their upper matrices as
Gershgorin checks of untrusted factors, and the three displays from the enclosures; and the
centres of the source coefficients of (4.87). It embeds no file and has no `needs`. Seven modules
have the kernel checks of the stored tests (`Tests.lean` and the six block tests `BlockPhi…`,
`BlockRes…` with `Check`, `Pos`, `Neg`): 1,308 s of module time in the last build (35, 62, 66,
315, 280, 277 and 273 s), peak memory 14.7 GB for a module in the two builds before it
(measured). (4.81) and (4.82) are also proved here with no hypothesis, each from an
upper matrix that kernel programs give and one dense check (`MassTest.lean`, `GradientTest.lean`;
the second builds in 38 s), and every entry of the Gram matrix `H` is enclosed within `0.0099` of
its stored centre (`MassEnclosure.lean`). `Enclosures.lean` has `Θ_s^v ≤ 33.6` with no
hypothesis (`OddMatrix.thetaSBound`) and states what (4.78) and (4.87) need: two families of
entries of matrices for (4.78), and for (4.87) the residual of the solve of the trial and the
25 pairings of the residual columns with the eigenfunction. `BallEnclosures.lean` takes (4.78)
on to the ball integrals of the columns and their norms off the ball. `OddFamilyBounds.lean`
has (4.78) and (4.87) with no hypothesis (`OddMatrix.residual_le`,
`OddMatrix.eigenvalue_functional_le`).
`Bounds.lean` imports `ExactCert/OddQGram/Bound.lean`, so the first build of this library builds
the 122 modules of `NavierStokesNonuniquenessExactCertOddQGram`, and `MassTest.lean`,
`GradientTest.lean`, `MassEnclosure.lean` and `Enclosures.lean` import, between them, the four
families of batches of `NavierStokesNonuniquenessExactCertOddFields` (306 batches: the mass rows,
the gradient rows of the 25 fields, the gradient rows of the eigenfunction, the mass pairings
with the eigenfunction). `Enclosures.lean` also imports `ExactCert/OddCross/Bound.lean`, so the
first build of this library builds the 614 generated modules of
`NavierStokesNonuniquenessExactCertOddCross` too (400 of them are node modules), and
`ExactCert/OddCentres/Bound.lean`, so it builds the 121 generated modules of
`NavierStokesNonuniquenessExactCertOddCentres` as well (80 of them are node modules).
`OddFamilyBounds.lean` imports the last modules of three node families
(`ExactCert/OddPairing/PairingChecks.lean` and `ExteriorChecks.lean`,
`ExactCert/OddBall/Bound.lean`, `ExactCert/AuxSolve/SolveResidual.lean`), so the first build of
this library also builds `NavierStokesNonuniquenessExactCertOddPairing` (`1004` node modules,
about 125 hours of processor time), `NavierStokesNonuniquenessExactCertOddBall` (`512` node
modules) and `NavierStokesNonuniquenessExactCertAuxSolve`.
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddMatrix`. -/
lean_lib NavierStokesNonuniquenessExactCertOddMatrix where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddMatrix]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node certificates of the Gram matrix of the fields `Q ψ̄_j` of the `25` retained odd
eigenfunctions of the November data, in `NavierStokes/Nonuniqueness/ExactCert/OddQGram/`, and the
enclosure of the matrix `GQ` of the fields `q_j = Q ψ̄_j / λ̄_j` that (4.78), (4.81), (4.82), (4.87)
and `Θ_s^v` of arXiv:2509.25116v3 (pp. 43-44) use. The kernel of the forcing rows with zero tables
runs at the 1280 nodes of level 8's radial rule (80 modules of 16 nodes); 40 modules add the panels
and one the total. These 121 modules are written by
`Computation/Exact/generate-q-gram.py --sector odd`; the programs are in
`Exact/Forcing/SectorQPrograms.lean` and `OddQPrograms.lean`. `Bound.lean` is written by hand: every entry of `GQ` is within
`2⁻¹² / 25` of the stored centres of the matrix tests (`November.gramQOdd_enclosure`). It reads the
centres from `ExactCert/OddMatrix/Data.lean`. Every literal is computed when its module is
elaborated, so the library embeds no file and has no `needs`. Measured in two kernel builds: 13,422
and 19,604 s of module time for the 80 node modules (32 and 16 at a time), at most 3.0 GB a
process. Not a default target: `lake build NavierStokesNonuniquenessExactCertOddQGram`. -/
lean_lib NavierStokesNonuniquenessExactCertOddQGram where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddQGram]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The data rows of the `25` raw odd inverse fields `Φ_j^v` of the November data, in
`NavierStokes/Nonuniqueness/ExactCert/OddFields/`: the radial and swirl coefficients as exact numerators
on the grid `2⁻¹¹¹`, in signed slots of 186 bits, computed by Lean from the stored binary64 words when
the modules are elaborated, with the kernel check of every word (25 modules) and the coefficients of
`November.rawInverseOdd j` as these numerators (`Fields.lean`), their bound `2¹¹⁰` (`Bounds.lean`), and the
mass rows of the 25 fields: 76 batches of four `β` rows of the mass rule, each a stored 25 by 25 integer
matrix that the kernel recomputes (`MassRows00.lean` to `MassRows75.lean`, `MassSums.lean`; 11,162 s of module
time, 10.4 GB a process, five at a time by imports), and an integer matrix above the mass form of the fields
(`MassFinal.lean`), from which (4.81) of arXiv:2509.25116v3 (p. 43) follows
(`../OddMatrix/MassTest.lean`). For (4.82), which follows with no hypothesis
(`../OddMatrix/GradientTest.lean`), three more families. The gradient rows of the 25 fields on the
trapezoid rule with 306 intervals (`GradientPrograms.lean`): 77 batches of four `β` rows that the
kernel recomputes (`GradRows00.lean` to `GradRows76.lean`, `GradSums.lean`; 10,202 s of module time,
121 to 167 s a batch, 17.4 GB a process), and an integer matrix above the gradient form of the
fields (`GradientFinal.lean`). The eigenfunction as a field: its data rows on the grid `2⁻¹²⁷` in
slots of 202 bits with their kernel checks (`EigenWideRows.lean`, `EigenFieldWide.lean`,
`EigenFields.lean`), the 77 batches of its gradient rows (`EigenGradientPrograms.lean`,
`EigenGradRows00.lean` to `EigenGradRows76.lean`, `EigenGradSums.lean`; 3,071 s, 39 to 47 s a batch,
7.5 GB a process) and the bound `‖∇v_raw‖² ≤ 1.322` from them (`EigenGradientFinal.lean`). The mass
pairings of the 25 fields and of the eigenfunction with the eigenfunction, which is a 26th field of
the mass programs (`CrossPrograms.lean`, `CrossRows00.lean` to `CrossRows75.lean`, `CrossSums.lean`:
76 batches, 10,012 s, 116 to 169 s a batch, 9.3 GB a process). The node errors of the rounded mass
rows come from the sums of the stored numerators, which the kernel adds (`CoefficientSums.lean`),
and with them the pairings give `|b_j| ≤ 1.9·10⁻⁵` and `0.999998 ≤ ‖v_raw‖² ≤ 1.000002`
(`CrossFinal.lean`), and the mass rows read from both sides give the enclosure of the Gram matrix
`H` (`../OddMatrix/MassEnclosure.lean`). The trial `w̄` of (4.87) as a field in the layout of the
25 fields: its data rows with their kernel checks (`AuxiliaryWideRows.lean`,
`AuxiliaryFieldWide.lean`, `AuxiliaryFields.lean`; 4.8 s, 18 s and 5.3 s of module time), the
77 batches of its gradient rows, with the programs of the 25 fields for a family of one field
(`AuxiliaryGradientPrograms.lean`, `AuxiliaryGradRows00.lean` to `AuxiliaryGradRows76.lean`,
`AuxiliaryGradSums.lean`; 3,738 s, 39 to 60 s a batch, 16 minutes of wall time on four chains;
the checks call `cega`), and the bound `‖∇w̄‖² ≤ 89.16` from them (`AuxiliaryGradientFinal.lean`);
the 76 batches of its mass pairings with the eigenfunction, a family of two fields of the general
mass programs of `Exact/OddFields/MassFamilyPrograms.lean` (`AuxiliaryMassPrograms.lean`,
`AuxiliaryMassRows00.lean` to `AuxiliaryMassRows75.lean`, `AuxiliaryMassSums.lean`; 1,979 s, 24 to
35 s a batch, 7 minutes of wall time on five chains, at most 4.5 GB a process; the checks call
`cega`), and the bound `|⟨w̄, v̄⟩| ≤ 7.4·10⁻⁵` from them (`AuxiliaryMassFinal.lean`), which gives
`‖∇w⊥‖² ≤ 89.4` with no hypothesis (`../OddMatrix/Enclosures.lean`).
Written by
`Computation/Exact/generate-odd-field-rows.py`, `generate-odd-mass.py` and `generate-odd-gradient.py`. Its modules read the data through
`NavierStokesNonuniquenessExactData`, so the library embeds no file and has no `needs`. Not a default
target: `lake build NavierStokesNonuniquenessExactCertOddFields`. -/
lean_lib NavierStokesNonuniquenessExactCertOddFields where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddFields]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node family of the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = (λ̄_i)⁻¹ Q ψ̄_i` and
the `25` raw odd inverse fields `Φ_j` of the November data on the ball of radius `32`, in
`NavierStokes/Nonuniqueness/ExactCert/OddCross/`, for the bound `Θ_s^v ≤ 33.6` of arXiv:2509.25116v3
(pp. 40 and 46): the sector data of `30` fields (the `25` odd eigenvectors and five fields without
modes), the stored angular conversion columns with their kernel check, and the outputs of the kernel
of the forcing rows at the nodes of the rule with `40` panels of `32` nodes, in five blocks of five
stored fields, whose tables at a node are computed by the kernel from the stored coefficients
(`Exact/OddFields/BallStagePrograms.lean`, `BallRowPrograms.lean`, `BallCrossPrograms.lean`).
These 614 modules are written by `Computation/Exact/generate-odd-cross.py`. Two modules are
written by hand: `RadialCheck.lean` has the two kernel sums for the constants of the radial rule,
and `Bound.lean` has the enclosure of `X`: every entry is within `2.6·10⁻⁴` of its stored centre,
with no hypothesis (`November.crossQPhi_enclosure`). Its modules read the data through
`NavierStokesNonuniquenessExactData`, so the library embeds no file and has no `needs`.
Measured in one build on a busy box: the 400 node modules take 72.4 hours of module time (392 to
1305 s each with 16 to 48 of them at a time, at most 5.7 GB a process at its peak), 2 h 50 min of
wall time; the 200 panel modules 1,643 s; `Bound.lean` 53 s (9.4 GB at its peak).
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddCross`. -/
lean_lib NavierStokesNonuniquenessExactCertOddCross where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddCross]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node family of the pairings `⟨Q ψ̄_j, v_raw⟩` of the fields `Q ψ̄_j` of the `25` retained
odd eigenfunctions with the stored eigenfunction `v_raw` of the November data on the ball of
radius `32`, in `NavierStokes/Nonuniqueness/ExactCert/OddCentres/`, for the `25` source coefficients
`μ_j - ⟨Q ψ̄_j, v̄⟩` of the bound (4.87) of arXiv:2509.25116v3 (p. 43): the outputs of the kernel of
the forcing rows at the nodes of the rule with `40` panels of `32` nodes, for one block of `30`
fields whose one table field is `v_raw` at the scale `2⁻⁶`. Its table at a node is computed by
the kernel from the stored coefficients (`Exact/OddFields/BallStagePrograms.lean`,
`BallRowPrograms.lean`, `BallBlockPrograms.lean`). The sector data and the conversion columns are
those of `NavierStokesNonuniquenessExactCertOddCross` (`PsiData.lean`, `ConvCols.lean`), which the
programs import. These 121 modules (80 node modules of 16 nodes, 40 panels, one total) are
written by `Computation/Exact/generate-odd-cross.py --part centres`. `Bound.lean` is written
by hand: the `25` numbers `μ_j - ⟨Q ψ̄_j, v̄⟩` are within `10⁻⁴` of their stored centres, with no
hypothesis (`November.sourceCoefficient_enclosure`).
Its modules read the data through `NavierStokesNonuniquenessExactData`, so the library embeds
no file and has no `needs`. Measured on 2026-11-28: the 80 node modules take 224 to 377 s each,
24,292 s (6.75 h) of module time in all (72 of them with 32 at a time, 8 with 8 at a time); a
node process has 4.2 GB at its peak and 1.84 GB of anonymous memory; the 40 panels take 4.8 to
7.6 s each.
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddCentres`. -/
lean_lib NavierStokesNonuniquenessExactCertOddCentres where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddCentres]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The data of the row program of the residual `L_Ū Φ - λ Φ - ∇p` of the stored odd fields of the
November data, in `NavierStokes/Nonuniqueness/ExactCert/OddPrograms/`, for the bounds (4.78) and
(4.87) of arXiv:2509.25116v3 (p. 43): the radial, swirl and pressure coefficients of the `25` odd
inverse fields, of the eigenfunction and of the trial of (4.87) as exact numerators in slots of
`224` bits (`DataRows‹n›.lean`, `EigenDataRows.lean`, `AuxiliaryDataRows.lean`), each with the
kernel check that the rows hold the stored words (`DataCheck‹j›.lean`, `EigenDataCheck.lean`,
`AuxiliaryDataCheck.lean`); the program itself is `Exact/OddPrograms/RowPrograms.lean`. The row and
check modules are written by `Computation/Exact/generate-odd-program-rows.py`; `DataPrograms.lean`
is written by hand. Its modules read the data through `NavierStokesNonuniquenessExactData`, so
the library embeds no file and has no `needs`.
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddPrograms`. -/
lean_lib NavierStokesNonuniquenessExactCertOddPrograms where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddPrograms]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node family of the pairings of the rows of the residual tables of the `25` odd inverse
fields with the rows of the weighted velocity of the eigenfunction of the November data, in
`NavierStokes/Nonuniqueness/ExactCert/OddPairing/`, for the bounds (4.78) and (4.87) of
arXiv:2509.25116v3 (p. 43): at each of the `8032` nodes `a π / 4016` of the mesh `2008` the
kernel computes the rows by the program of `Exact/OddPrograms/RowPrograms.lean` and tests, against
stored numbers with a tolerance, the forms `⟨R_j, V⟩` (the pairings of (4.87)), the forms
`⟨T_j, T_j⟩` of the columns `T_j = R_j - μ_j V` (their norms off the ball, for (4.78)) and the form
`⟨V, V⟩` (the norm of the eigenfunction). The stored numbers are floating point values of the
planner and prove nothing; the weights of the nodes are those of
`NavierStokesNonuniquenessExactCertEigenResidual`. `NodeCheck.lean` (definitions),
`Nodes0000.lean` to `Nodes1003.lean` (eight nodes each, chained by imports in twelve chains so
that a chain compiles one module at a time), `Batches00.lean` to `Batches12.lean` (the stored
values of the nodes as functions) and `NodesAll.lean` are written by
`Computation/Exact/generate-odd-pairing.py`. `PairingChecks.lean` and `ExteriorChecks.lean`
(`generate-odd-pairing-totals.py`, `generate-odd-exterior-totals.py`, from the sums of
`Computation/Exact/odd-pairing-bounds.txt`) have the kernel sums of the stored values over the
nodes and, from them, with no hypothesis, the `25` pairings of (4.87), the norm of the
eigenfunction within `10⁻⁹` and the `25` norms off the ball of (4.78). The weights of the rule
off the ball are sawtooth sums of the table of the mesh: `SawtoothRow.lean`,
`SawtoothRows0.lean` to `SawtoothRows7.lean`, `SawtoothChecks0.lean` to `SawtoothChecks7.lean`
and `SawtoothAll.lean` (`generate-sawtooth-rows.py`). Ten modules are written by hand; they take
the passed tests and the sums to the integrals. Its modules read the data through the modules
of `NavierStokesNonuniquenessExactCertOddPrograms` and of the even operator family, so the
library embeds no file and has no `needs`. Measured: a node module takes 6 to 10 minutes when
twelve are compiled at once (two declarations of 20 to 28 s a node) and 16.2 to 16.8 GB, the
`1004` of them about 125 hours of processor time; a module of sawtooth checks 8 to 16 minutes
and 2 GB; `PairingChecks.lean` 19 minutes and `ExteriorChecks.lean` 9 minutes, about 7 GB each.
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddPairing`. -/
lean_lib NavierStokesNonuniquenessExactCertOddPairing where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddPairing]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of the residual of the solve of the trial of (4.87) of arXiv:2509.25116v3
(pp. 39 and 43) for the November data, in `NavierStokes/Nonuniqueness/ExactCert/AuxSolve/`: the
bound `‖Z - η w̄‖² ≤ 4.6·10⁻³` at `η = 0.23187`, which is the first field of
`OddMatrix.AuxiliaryEnclosures`. `SolveResidual.lean` has it with no hypothesis
(`AuxSolve.integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le`), from two node families.
The period family bounds three norms at the `8032` nodes of the mesh `2008`, of the table part
`T⁰` of the residual, of its adjoint part and of the Laplacian of the stored eigenfunction:
`PeriodNodes0.lean` to `PeriodNodes250.lean` (32 nodes each) and `PeriodNodes.lean`, which joins
them, are written by `Computation/Exact/generate-solve-period.py`, and `PeriodBound.lean` has
the three bounds. The ball family has the pairings of `T⁰` with the fields `Q ψ̄_j` at the
`2048` nodes of the radial rule with `64` panels: `BallNodes0.lean` to `BallNodes255.lean`
(8 nodes each), `BallPanel0.lean` to `BallPanel63.lean` and `BallTotals.lean` are written by
`Computation/Exact/generate-solve-ball.py`. The node modules of each family are chained by
imports in twelve chains, so that a chain compiles one module at a time. `GramCheck.lean` is the
kernel check that the form of the Gram matrix `GQ` of the fields `q_j` at the stored centres of
the source coefficients is at most `148.3543` (`AuxSolve.dotProduct_gramQOdd_mulVec_centerC_le`).
The other 22 modules are written by hand; they have the checks of a node and take the passed
checks and the totals to the bound. The theory is `Exact/AuxSolve/`. Its modules read the data
through the modules of other libraries of this file, among them the row program of the odd
fields, the ball family of the odd columns and the even operator family, so the library embeds
no file and has no `needs`. `SolveResidual.lean` imports `ExactCert/OddMatrix/Enclosures.lean`
for the structure, so the first build of this library also builds what that module imports (see
`NavierStokesNonuniquenessExactCertOddMatrix`).
Not a default target: `lake build NavierStokesNonuniquenessExactCertAuxSolve`. -/
lean_lib NavierStokesNonuniquenessExactCertAuxSolve where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.AuxSolve]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node family of the raw residual columns of the odd family on the ball of radius `32`, in
`NavierStokes/Nonuniqueness/ExactCert/OddBall/`, for the bound (4.78) of arXiv:2509.25116v3
(p. 43): at the nodes of the radial rule with `64` panels, the table rows of the 25 columns
`E_j = Q ψ̄_j + T_j` from the row program of the stored odd fields
(`NavierStokesNonuniquenessExactCertOddPrograms`), in groups of five columns, and the outputs of
the node kernel for the pairs of the columns with each other and with the fields `Q ψ̄_i`
(`Programs.lean`). Its modules read the data through the libraries of the row program and of the
ball matrices and compute their literals with the kernel's evaluator when they are elaborated, so
the library embeds no file and has no `needs`.
Not a default target: `lake build NavierStokesNonuniquenessExactCertOddBall`. -/
lean_lib NavierStokesNonuniquenessExactCertOddBall where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OddBall]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificate of the Gram matrix of the fields `q_j = (λ̄_j)⁻¹ Q ψ̄_j` of the November data on the
ball of radius `32`, in `NavierStokes/Nonuniqueness/ExactCert/Forcing/`, for (4.84) and the other bounds
of the finite-rank map `G^U` of arXiv:2509.25116v3 (p. 43): the rows in `θ` of the three frame
components of `Q ψ̄_j` at the 1280 nodes of level 8's radial rule, from level 8's node tables of the ball
modes, the stored eigenvectors of `eig.mat` and the coefficients of `approx_Q.mat`, paired against the
moments of `sin θ`. Its modules read the data through `NavierStokesNonuniquenessExactData` and the
libraries of the ball matrices, and compute their literals when they are elaborated, so the library
embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertForcing`. -/
lean_lib NavierStokesNonuniquenessExactCertForcing where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Forcing]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node certificates of the Gram matrix of the fields `Q ψ̄_j` of the `18` retained even
eigenfunctions of the November data, in `NavierStokes/Nonuniqueness/ExactCert/EvenQGram/`, for (4.84) and
the other bounds of the finite-rank map `G^U` of arXiv:2509.25116v3 (p. 43): the kernel of the forcing
rows with zero tables at the 1280 nodes of level 8's radial rule (80 modules of 16 nodes), the sums of the
40 panels and their total. Written by `Computation/Exact/generate-even-q-gram.py`; the programs are in
`Exact/Forcing/EvenQPrograms.lean` and the small certificates they read in the library above. Every
literal is computed when its module is elaborated, so the library embeds no file and has no `needs`. Not
a default target: `lake build NavierStokesNonuniquenessExactCertEvenQGram`. -/
lean_lib NavierStokesNonuniquenessExactCertEvenQGram where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.EvenQGram]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of the Gram matrices of the `18` even inverse fields `φ_j^U` of the November data
over `ℝ³`, in `NavierStokes/Nonuniqueness/ExactCert/TrialGram/`, the second matrices of (4.79) and (4.80)
of arXiv:2509.25116v3 (p. 43). The mass Gram matrix: level 8's mass program on the exact 606-panel rule,
with the first stage of the fields in slots of 186 bits and one more rounding, in 76 batches of four `β`
rows, their collection and the upper matrix of the mass form (`Computation/Exact/generate-trial-mass.py`,
programs in `Exact/Trial/MassPrograms.lean`). The gradient Gram matrix: eleven modules of stored Gram
matrices of level 8's angular rows, 76 batches of four `β` rows and their collection
(`Computation/Exact/generate-trial-grad.py`, programs in `Exact/Trial/GradPrograms.lean`), the kernel
tests of the stored matrices, and the bounds (4.79) and (4.80) (`Bound.lean`, `GradBound.lean`).
Every literal is computed when its module is elaborated, so the library embeds no file and has no
`needs`. Not a default target: `lake build NavierStokesNonuniquenessExactCertTrialGram`. -/
lean_lib NavierStokesNonuniquenessExactCertTrialGram where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.TrialGram]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificates of the Gram matrix of the `18` fields `F_j^U = (φ_j^U·∇) v̄ + (v̄·∇) φ_j^U` of the
November data over `ℝ³`, in `NavierStokes/Nonuniqueness/ExactCert/ForcingGram/`, for (4.83) of
arXiv:2509.25116v3 (p. 43): the table of cosines and sines at the nodes `k π / 2424` of the exact period
rule with the kernel check of every entry, the weights of the 1,211 rows (`Weights*.lean`), the moment row
and the coefficient rows of the odd class with their checks, the kernel checks of the rows (`Rows*.lean`,
written by `Computation/Exact/generate-forcing-rows.py`), their weighted totals (`Totals.lean`) and the
dense check (`Bound.lean`) and the soundness of the rows (`RowFinal.lean`, `EvenBridge.lean`,
`EigenParts.lean`, `Final.lean`). (4.83) is `November.even_forcing_le` (`EvenForcingBound.lean`):
the two hypotheses of
`even_forcing_le_of_mass_of_near` (`Final.lean`), the lower bound `0.999` of the mass of the raw eigenfunction and
`EigenRowsNear`, are theorems of the certificate of the eigenpair, which `EigenNear.lean` and `EvenForcingBound.lean`
import (`NavierStokesNonuniquenessExactCertEigenResidual`, with its 2009 row checks). Every literal
is computed when its module is elaborated, so the library embeds no file and has no `needs`. Not a default
target: `lake build NavierStokesNonuniquenessExactCertForcingGram`. -/
lean_lib NavierStokesNonuniquenessExactCertForcingGram where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.ForcingGram]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The certificate of the bound (4.71) of arXiv:2509.25116v3 for the profile of the November data, in
`NavierStokes/Nonuniqueness/ExactCert/Strain/`. Inside the ball of radius 32 (`Fourth*`, `Inner*`,
`InnerFinal.lean`, which proves (4.71)): tests of a quadratic model of the velocity derivative plus `Q` on the
cells of the mesh, with the fourth differences of the stored rows for the distance from the model; never build
the library or `InnerFinal` in one call from an empty build (twelve chains of tests of 15 GB each). Outside the
ball: the symmetric part of
the frame matrix of the velocity derivative at the nodes of the mesh of the residual certificate, from 12
factor rows of its program, with the second differences across and along the rows and Sylvester's
criterion at the nodes of the rows `j ≥ 869`, which cover the outside of the ball. Its modules read the
tables and the data rows of `NavierStokesNonuniquenessExactCertResidual`, so the library embeds no file and
has no `needs`. Not a default target: `lake build NavierStokesNonuniquenessExactCertStrain`. -/
lean_lib NavierStokesNonuniquenessExactCertStrain where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.Strain]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The stored table of the inverse residuals of the even sector of the November data, in
`NavierStokes/Nonuniqueness/ExactCert/InverseResidualTable/`, for (4.77) of arXiv:2509.25116v3 (p. 43):
18 table fields `P_j` of level 8's class (coefficients on `cos 2mβ`, `m ≤ 300`, times 150 angular modes)
on the grid `2⁻⁴⁰`, near the operator part of the residuals. Any table is valid in the certificate; this
one is a rounded projection written by a planning script. Its modules embed the three text files of
`Data/`, so the library lists `SymLean.embeddedInputs`: a change of one of these files rebuilds the
library. Written by `Computation/Exact/generate-residual-ball.py`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertInverseResidualTable`. -/
lean_lib NavierStokesNonuniquenessExactCertInverseResidualTable where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable]
  needs := #[`@/NavierStokesNonuniquenessExactCertInverseResidualTable:SymLean.embeddedInputs]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The node certificates of the Gram matrix of the fields `Q ψ̄_j + P_j` of the even sector of the
November data on the ball, in `NavierStokes/Nonuniqueness/ExactCert/InverseResidualBall/`, for (4.77) of
arXiv:2509.25116v3 (p. 43): the kernel of the forcing rows with the rows of the stored table at the 1280
nodes of level 8's radial rule (80 modules of 16 nodes), the sums of the 40 panels and their total.
Written by `Computation/Exact/generate-residual-ball.py`; the programs are in
`Exact/InverseResidual/BallPrograms.lean`. The meaning of a node is proved
(`Exact/InverseResidual/BallNode.lean`), and so is the enclosure of the Gram matrix from the total
(`November.inverseBall_hG`, `Bound.lean`). (4.77) is proved in the library
`NavierStokesNonuniquenessExactCertOperatorRows` (`November.even_residual_le`), which uses this family. Every literal is computed when its module is elaborated, so the library embeds no file and has no
`needs`. Not a default target: `lake build NavierStokesNonuniquenessExactCertInverseResidualBall`. -/
lean_lib NavierStokesNonuniquenessExactCertInverseResidualBall where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The values of the program of the energy outside the ball of radius `32` for the 18 stored table
fields `P_j` of the November data, in `NavierStokes/Nonuniqueness/ExactCert/InverseResidualOutside/`, for
(4.77) of arXiv:2509.25116v3 (p. 43): level 8's program of the exterior moments with the widths of the
stored table (`Exact/InverseResidual/TableExteriorPrograms.lean`), 54 kernel-checked integers, written by
`Computation/Exact/generate-residual-outside.py`, and the bounds of the 18 fields outside the ball that
follow from them (`Bound.lean`: `inverseTable_hout`). (4.77) is not proved in this library: `Reduction.lean`
gives it from the operator part of the residuals and one inequality between numbers, whose known sum the
kernel evaluates (`FinalSum.lean`); `FinalUniform.lean` has `even_residual_le_of_operator_le`, (4.77) from the bound
`1.5 · 10⁻⁵` of every operator part less the stored table and nothing else. That bound is proved in the
library `NavierStokesNonuniquenessExactCertOperatorRows` (`November.even_residual_le`).
Every literal is computed when its module is elaborated, so the library embeds no file and has no
`needs`. Not a default target: `lake build NavierStokesNonuniquenessExactCertInverseResidualOutside`. -/
lean_lib NavierStokesNonuniquenessExactCertInverseResidualOutside where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The rows of the operator part of the residuals of the 18 even inverse fields of the November data less
their stored tables, in `NavierStokes/Nonuniqueness/ExactCert/OperatorRows/`, for (4.77) of
arXiv:2509.25116v3 (p. 43): the stored angular rows of the fields and of the profile, the pressure rows, the
moment row, and for each of the 1411 rows `β_a = a π / 2820` of level 8's exact rule on the mesh `1410` the
kernel check of the three forms of every field (`Rows*.lean`, collected in `RowsAll.lean`: `opRow_check`),
and the kernel checks that the stored rows are the rows of their programs (`LamRows.lean`, `LamSizes.lean`,
`MomentCheck.lean`, `PressWords.lean`), written by `Computation/Exact/generate-operator-rows.py` for the
program of `Exact/InverseResidual/OperatorRowPrograms.lean`. Eighteen modules are written by hand: `Instance.lean`
and `InstanceData.lean` state what the record of the November data reads, `TotalCheck.lean` has the kernel
total of the stored values (`opTotalAt_le`), `WeightBounds.lean` the integer coefficients of the three forms,
`StageSums.lean` and `StageSumsProfile.lean` the kernel checks of the weighted sums of the data rows of the
first stages, `StageNear.lean` the distances, sizes and fits of the first stages of the record,
`AngularNear.lean` the entries, parities and sizes of its stored angular rows, `Final.lean` the theorem
`even_residual_le_of_rows`, `RowBound.lean` the theorem `even_residual_le_of_rowsNear`,
`RowNear.lean` its hypothesis `OpRowsNear` from one record for each of the 27 leaves and of the two
pressure rows of a mesh row,
`NodeDefs.lean` the integers, the exact values and the numbers of the 23 first stages, the 23 vectors of
scalars and the 27 leaves, `NodeStages.lean`, `NodeVectors.lean`, `LeafFacts.lean`, `LeafRounded.lean` and
`LeafMoved.lean` the records, and `EvenResidualBound.lean` the theorem `November.even_residual_le`: (4.77) with no hypothesis.
Every literal is computed when its module is elaborated, so the library embeds no file and has no `needs`. Not a default target:
`lake build NavierStokesNonuniquenessExactCertOperatorRows`. -/
lean_lib NavierStokesNonuniquenessExactCertOperatorRows where
  roots := #[]
  globs := #[.submodules `NavierStokes.Nonuniqueness.ExactCert.OperatorRows]
  moreLeanArgs := certificateLibArgs
  weakLeanArgs := certificateBudgetArgs

/-- The proof of Hou, Wang and Yang exactly as arXiv:2509.25116v3 prints it, with the constants of the
authors' November data, in `NavierStokes/Nonuniqueness/Exact/` (every folder but `Data/`, which is the
library above; the globs name the folders one by one so that no module is in two libraries). It is
built next to the existing proof of level 8, which takes its own route, and does not change it. Not a
default target: `lake build NavierStokesNonuniquenessExact`. -/
lean_lib NavierStokesNonuniquenessExact where
  roots := #[]
  globs :=
    #[`LerayHopfFamily, `LerayHopfFamilyLevel].map
      (.one <| `NavierStokes.Nonuniqueness.Exact ++ ·) ++
    #[`Appendix, `AuxSolve, `Ball, `BallRule, `Candidates, `Cert, `Comparator, `Compensation,
      `Constants, `Construction, `Eigenpair, `FiniteRank, `Forcing, `Framework, `InverseResidual,
      `Leray, `Localization, `Numerics, `Odd, `OddBall, `OddFields, `OddPrograms, `Profile,
      `Regularity, `RowPairing, `SelfSimilar, `Statement, `Transport, `Trial, `Uniqueness].map
      (.submodules <| `NavierStokes.Nonuniqueness.Exact ++ ·)
  needs := #[`@/NavierStokesNonuniquenessExact:SymLean.embeddedInputs]
  moreLeanArgs := certificateLibArgs

/-- General mathematics written for the paper-exact proof of level 8 that belongs in PDEAtlas, SymLean
or FloatLib: each folder of `Upstream/` is named after the library it moves to, and its modules use
that library's namespaces, so that moving them is a change of path only. Not a default target:
`lake build Upstream`. -/
lean_lib Upstream where
  roots := #[]
  globs := #[.submodules `Upstream]
  moreLeanArgs := certificateLibArgs

/-- Six sharp Hölder bounds used for the inviscid, unforced 2D Boussinesq equations in the upper
half-plane with horizontal reflection symmetry. The exact rational tables are build inputs;
the proofs check their inequalities in Lean. Not a default target. -/
lean_lib HolderConstants where
  roots := #[]
  globs := #[.submodules `HolderConstants]
  allowNonModules := true
  needs := #[`@/HolderConstants:SymLean.embeddedInputs]
  leanOptions := standardOptions

/-- The six velocity bounds used by Chen and Hou for the inviscid, unforced 2D Boussinesq
equations in the upper half-plane with horizontal reflection symmetry. The shear estimates use
the exact anisotropy of the weight, not its rounded decimal. Not a default target. -/
lean_lib BoussinesqBoundarySharpHolder where
  roots := #[]
  globs := #[.submodules `BoussinesqBlowup.BoundarySharpHolder]
  allowNonModules := true
  leanOptions := standardOptions

-- Beside the ladder: a stationary problem, where the singularity is in space and not in time.
/-- De Giorgi's discontinuous solution of a linear elliptic system,
`Elliptic.DeGiorgi.counterexample`, in `Elliptic/`: for every `n ≥ 3` the map `x |x|^(-γ)` is a
weak solution in `W^{1,2}` of a system with bounded measurable coefficients on the unit ball of
`ℝⁿ`, minimizes its energy, and is unbounded near the origin. `Elliptic.Defs` imports Mathlib
only and holds the definitions that the statement file
`ComparatorChallenges/DeGiorgiCounterexample.lean` repeats. The weak gradient is defined with
Mathlib alone and proved to be the table of the weak derivatives of PDEAtlas.
`Elliptic.GiustiMiranda` proves the Euler equations for the map `x / |x|` of Giusti and Miranda,
whose coefficients are analytic in the solution. -/
@[default_target] lean_lib Elliptic where
  roots := #[]
  globs := #[.submodules `Elliptic]
  allowNonModules := true
  leanOptions := standardOptions

-- Outside the ladder: the questions about a result, the lemmas that the OpenAI proofs share and
-- the challenge statements.
/-- Questions about a result and the theorems that answer them, in `Questions/`: the one
mechanism of the repository for tags. The command `register_question` declares a question, and
the tag has the form `@[answers force analytic : family]`: the questions that a theorem answers
and a word that says how much it covers (`all`, `family`, `construction`, `example`, or `lemma`
for a general lemma that is not about the flows). A tag can also be given after the declaration,
with `attribute [answers "bb-steps" : all] T`. The commands `#questions` and `#questions_json`
list the tagged theorems of each question and, computed from the checked proof terms, which of
them uses which. The command `recovers T := proof` proves the statement of an existing theorem
`T` again from other results, adds no declaration and records the link. `Questions.NavierStokes`
declares the seven questions about the forced Navier–Stokes blowup of level 7, and the libraries
of `NavierStokes/` tag their headline theorems. `Questions.BoundaryBlowup` declares the four
questions about the boundary blowup of level 6.5, and the outlines of its two libraries tag the
theorems of their steps. `Questions.Euler` declares the three questions about the Euler blowup of
level 6; `Euler/Torus/Outline.lean` tags the theorems of the torus proof, and
`scripts/EulerRelations.lean` tags those of the two proofs on `ℝ³` from outside.
`Questions.Elliptic` declares the three questions about elliptic systems, and
`Elliptic/DeGiorgi/Counterexample.lean` and `Elliptic/GiustiMiranda.lean` tag the theorems of the
library `Elliptic`. The modules prove no theorem about an equation. They are modules of
Lean's module system, so that modules of both kinds can import them. -/
@[default_target] lean_lib Questions where
  roots := #[]
  globs := #[.submodules `Questions]
  allowNonModules := true
  leanOptions := standardOptions

/-- The web of constants, in `Constants/`: the numbers of the proofs, their values with their
sources, and the theorems that link them. `register_constant` declares a constant with its
direction (`upper` or `lower`) and its meaning in Lean, `constant_source` a citation, a printed
or an estimated value, and the attributes `@[bounds c]`, `@[derives c]` and `@[closes k]` tag the
theorems that prove a value, derive a value from the values of inputs, and make a condition
hold. `propagate_constants` computes the best value of every constant and proves each new value
in Lean, with the numerical checks of SymLean's `CAS.Cert`; `#constants_whatif` shows what a
hypothetical value changes, and `#constants_json` writes the record for the site. The
expressions are SymLean's `CAS.Verified.Expr`. `Constants.Tests` checks it on an invented chain
of constants. -/
@[default_target] lean_lib Constants where
  roots := #[]
  globs := #[.submodules `Constants]
  allowNonModules := true
  leanOptions := standardOptions

/-- The lemmas that the OpenAI proofs share, in `Core/`. The De Gregorio and forced Euler proofs
each import one of them. The torus Euler proof imports `Core.Algebra.AbsDiv`, which it shares
with the forced Navier–Stokes proof, and `Core.Geometry.LineReflection`, which it shares with the
Euler proof on `ℝ³`. The Navier–Stokes library without a force imports
`Core.Calculus.IteratedDeriv` and `Core.Integration.ParameterIntegral`, each for one lemma, and
`Core.Geometry.EuclideanNotation`. -/
@[default_target] lean_lib Core where
  roots := #[]
  globs := #[.submodules `Core]
  leanOptions := standardOptions

/-- The statement files at the top of `ComparatorChallenges/`, by module name. The folder
`ComparatorChallenges/NavierStokesUnforced/` is the library `NavierStokesUnforcedChallenges`,
which has other options, so the library `ComparatorChallenges` lists its modules one by one. -/
def challengeModules : Array Lean.Name := #[
  `AffineCore, `BoussinesqBlowup, `BoussinesqHalfPlane, `BoussinesqWholePlane,
  `BoussinesqWholePlaneCauchy,
  `DeGiorgiCounterexample, `DeGregorioBlowup, `DeGregorioBlowupExtended, `Euler, `EulerBlowup,
  `EulerTorus, `NavierStokes, `NavierStokesNonuniqueness, `NavierStokesNonuniquenessExact,
  `NavierStokesNonuniquenessNovember]

-- A statement file at the top of `ComparatorChallenges/` that is missing from `challengeModules`
-- would belong to no library and would not be built. The configuration fails instead.
#eval show IO Unit from do
  for entry in ← (__dir__ / "ComparatorChallenges").readDir do
    if entry.fileName.endsWith ".lean" then
      let module := (entry.fileName.dropEnd 5).toName
      unless challengeModules.contains module do
        throw <| IO.userError
          s!"lakefile.lean: add `{module}` to `challengeModules`: \
            ComparatorChallenges/{entry.fileName} is in no library"

/-- The statement files of the Comparator challenges at the top of `ComparatorChallenges/`, which
import Mathlib only; `NavierStokesNonuniquenessNovember` imports `NavierStokesNonuniqueness` and
adds a theorem. -/
@[default_target] lean_lib ComparatorChallenges where
  roots := #[]
  globs := challengeModules.map (.one <| `ComparatorChallenges ++ ·)
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- The statement files of level 9, in `ComparatorChallenges/NavierStokesUnforced/`: the ten of the
Lean package of Alpöge and Buckmaster on the Navier–Stokes equations without a force, and
`FractionalCellSystemTheorems`, which was written here. They have the options of that package
(`unforcedOptions`): with the default options the definitions of the statement files elaborate to
other instance terms than the definitions of the library `NavierStokesUnforced`, and Comparator
reports a mismatch. Nine files import Mathlib and each other; `CellLayerTheorems` and
`FractionalCellSystemTheorems` import the definitions of the library. -/
@[default_target] lean_lib NavierStokesUnforcedChallenges where
  roots := #[]
  globs := #[.submodules `ComparatorChallenges.NavierStokesUnforced]
  allowNonModules := true
  leanOptions := unforcedOptions
