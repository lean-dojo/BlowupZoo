import Lake

open Lake DSL

/-- The checking profile of the numerical certificates, which this package passes on to SymLean
and LeanPDE. The default `kernel` checks every `cega [fast]` certificate in the kernel and builds
into `.lake/build`; `fast` (alias `native`) evaluates them with compiled code, which also trusts
Lean's compiler, and builds into `.lake/build-fast`. Select it with
`lake build -R -Kcertificates=fast` and return with `lake build -R -Kcertificates=kernel`. -/
def certificatesMode : String :=
  match (get_config? certificates).getD "kernel" with
  | "kernel" => "kernel"
  | "fast" | "native" => "fast"
  | value => panic! s!"Unknown certificates profile '{value}'; use kernel or fast"

package BlowupZoo where
  version := v!"0.1.0"
  buildDir := if certificatesMode == "fast" then ".lake/build-fast" else ".lake/build"

-- SymLean supplies the computer algebra system, with the `cas` and `cega` tactics and the rational
-- interval arithmetic, and brings FloatLib at the revision SymLean pins. LeanPDE supplies the
-- partial-derivative calculus and the fluid proof engines.
require SymLean from git "https://github.com/Robertboy18/SymLean.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require LeanPDE from git "https://github.com/Robertboy18/PDEAtlas.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require "leanprover-community" / mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

require "leanprover" / Comparator from git
  "https://github.com/leanprover/comparator.git" @ "v4.35.0"

/-- The options of the Alpöge–Buckmaster and OpenAI libraries: Mathlib's standard linter set, a
default limit of 1,500 lines per file, and warnings as errors. -/
def standardOptions : Array LeanOption := #[
  ⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`autoImplicit, false⟩,
  ⟨`weak.linter.mathlibStandardSet, true⟩, ⟨`weak.linter.style.longFile, .ofNat 1500⟩,
  ⟨`warningAsError, true⟩]

/-- The options of the `Original` libraries: `standardOptions` without the limit on the length of a
line, because their modules are the modules of the original proofs with `Original` added to the
names of the copied modules they import. -/
def originalOptions : Array LeanOption :=
  standardOptions.push ⟨`weak.linter.style.longLine, false⟩

/-- The Lean arguments of the libraries that use LeanPDE's certificates, as in LeanPDE: one
thread per compiler, so a kernel-profile certificate module holds the checks of one declaration
at a time, LeanPDE's linters with warnings as errors, and the certificate profile. -/
def certificateLibArgs : Array String := #[
  "-j1",
  "-Dpp.unicode.fun=true",
  "-DautoImplicit=false",
  "-DrelaxedAutoImplicit=false",
  "-Dweak.linter.mathlibStandardSet=true",
  "-DwarningAsError=true",
  if certificatesMode == "fast" then "-Dweak.cega.nativeCertificates=true"
  else "-Dweak.cega.nativeCertificates=false"]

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
/-- Blowup for nonlinear wave equations, in `Wave/`: Levine's theorem `Wave.levine` with the bound
on the lifespan `Wave.lifespan_le`, John's theorem `Wave.john`, their maximal solutions in `ℝ³`,
`Wave.levine_maximal` and `Wave.john_maximal`, and for smooth data the solutions that are
unbounded near a finite time, `Wave.levine_unbounded` and `Wave.john_unbounded`, each with
explicit data. -/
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
`EulerBlowup` use, apart from the generated certificates. -/
@[default_target] lean_lib BoussinesqBlowup where
  roots := #[]
  globs :=
    #[`Solution, `Basic, `Elementary, `Main, `Outline, `OverTiltProfile, `Reduced, `Rescaling,
      `Hypotheses, `Num.Cert.DAll, `Num.Cert.Final01].map (.one <| `BoussinesqBlowup ++ ·) ++
    #[`Analysis, `CurlInversion, `Evolution, `Fan, `Frame, `Hypotheses, `Kit, `Layer, `Lit,
      `Num.FlatStepTableData, `ReducedSystem, `SolutionConstruction, `StageStep, `Tower,
      `TowerData, `TowerEstimates, `Uniqueness].map (.submodules <| `BoussinesqBlowup ++ ·) ++
    numModules.map (.one <| `BoussinesqBlowup.Num ++ ·)
  allowNonModules := true
  leanOptions := standardOptions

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
`EulerBlowup/`. The unforced Euler blowup is the library `Euler`. -/
@[default_target] lean_lib EulerBlowup where
  roots := #[]
  globs := #[.submodules `EulerBlowup]
  allowNonModules := true
  leanOptions := standardOptions

/-- OpenAI's unforced Euler blowup, `Euler.exists_compact_smooth_euler_singularity`, in `Euler/`.
The forced Euler blowup is the library `EulerBlowup`. -/
@[default_target] lean_lib Euler where
  roots := #[]
  globs :=
    #[`Amplification, `Breakdown, `Construction, `Correction, `Mean, `Packets, `Transverse].map
      (.andSubmodules <| `Euler ++ ·) ++
    #[`Analysis, `Compactness, `Comparator, `LocalTheory, `Scaling, `Vorticity].map
      (.submodules <| `Euler ++ ·) ++
    #[.one `Euler.Outline]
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

-- Level 7: the forced Navier–Stokes equations.
/-- OpenAI's forced Navier–Stokes blowup, the Clay alternatives (C) and (D)
`NavierStokes.Comparator.navier_stokes_breakdown_R3` and `_periodic`, in `NavierStokes/` apart
from `NavierStokes/Nonuniqueness/`. -/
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

-- Level 8: the nonuniqueness of the Navier–Stokes equations.
/-- The Navier–Stokes nonuniqueness of Hou, Wang and Yang, `NavierStokes.nonuniqueness`, in
`NavierStokes/Nonuniqueness/`, with the location of the unstable eigenvalue. Its certificates
embed their data with `include_str` and read their literals from `NavierStokes/Nonuniqueness/Data/`
with `precomputed%`. -/
@[default_target] lean_lib NavierStokesNonuniqueness where
  roots := #[]
  globs := #[.andSubmodules `NavierStokes.Nonuniqueness]
  needs := #[`@/NavierStokesNonuniqueness:SymLean.embeddedInputs,
    `@/NavierStokesNonuniqueness:BlowupZoo.precomputedInputs]
  moreLeanArgs := certificateLibArgs

-- Outside the ladder: the lemmas that the OpenAI proofs share and the challenge statements.
/-- The lemmas that the OpenAI proofs share, in `Core/`. The De Gregorio and forced Euler proofs
each import one of them. -/
@[default_target] lean_lib Core where
  roots := #[]
  globs := #[.submodules `Core]
  leanOptions := standardOptions

/-- The statement files of the Comparator challenges, which import Mathlib only. -/
@[default_target] lean_lib ComparatorChallenges where
  roots := #[]
  globs := #[.submodules `ComparatorChallenges]
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩]
