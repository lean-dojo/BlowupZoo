# The original proofs of two steps of level 7

This folder is the Lake library `NavierStokesOriginal`. It holds the original proofs of the two steps of the forced
Navier–Stokes blowup that the default library proves differently. Each step has a theorem under a name in
`NavierStokes.Original`. After the theorem name it has the text of the default theorem. Both are the original
statements: they are about original definitions that differ from the default ones.

| Step | Original argument | Theorem here | Default theorem | The definitions that differ |
| --- | --- | --- | --- | --- |
| the tilt of the loop of Lemma C.1 | an exponential tilt whose variance is solved for | `NavierStokes.Original.family_joint_contDiffOn` ([`Profiles/Cone/TrueLoop.lean`](Profiles/Cone/TrueLoop.lean)) | `NavierStokes.TrueConeLoop.family_joint_contDiffOn` | `NavierStokes.TrueConeLoop.seedTilt`: here the exponential tilt `NavierStokes.LoopVariance.solvedTilt`, in the default library `NavierStokes.SmoothLoop.poissonTilt` |
| the agreement of the charts of a correction state | all seven fields of the state are compared, and the run invariant is proved from that | `NavierStokes.Original.state_runInvariant` ([`Actual.lean`](Actual.lean)) | `NavierStokes.SelectedCyclePreservation.state_runInvariant` | `NavierStokes.PhysicalResidualNaturality.StateOn`: seven fields here, three in the default library; `NavierStokes.SelectedCycleCoherence.StateCoherent` and `Coherent`, built on it, and `Coherent` has the field `axis` only here |

The original chart comparison also proves facts that the default proof does not state: the oscillatory pressure, the
excluded errors and the axis alias of a state agree between the charts, up to their scales, for a general recurrence
(`NavierStokes.CycleStateCoherence.iterate_state_axis` in
[`Iteration/Cycle/State/Coherence.lean`](Iteration/Cycle/State/Coherence.lean)).

Each module here is a module of an original step that the default proof changed or deleted, or one between such
modules, with `Original` added to the names of the modules it imports from this folder. Everything else is imported
from the default library. The modules here keep the declaration names of the original proof, and Lean rejects an
import that declares a name a second time. So a module here cannot be imported together with the default module of
the same path (138 of the 139 modules have one, and each pair declares a common name). The two steps cannot be
imported together either: `NavierStokes.Original.Actual` imports the default modules of the tilt
(`NavierStokes.Analysis.Parametric.Rephase`, `NavierStokes.Analysis.Smooth.Families.Loop`,
`NavierStokes.Profiles.Cone.TrueLoop`). So the run of `NavierStokes.Original.state_runInvariant` is built with the
default tilt, and the axioms of the original tilt have their own script. The library is
not a default target:

```sh
lake build NavierStokesOriginal
lake env lean scripts/PrintAxiomsOriginal.lean
lake env lean scripts/PrintAxiomsOriginalTilt.lean
```
