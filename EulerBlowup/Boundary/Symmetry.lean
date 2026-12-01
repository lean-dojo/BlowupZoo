/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.DynamicRescaling
public import PDE.Fluid.Euler.Axisymmetric.CylinderMeridian

/-!
# The reflection class of the rescaled Euler system

## Motivation

The blowup solution is sought with the vorticity odd and the temperature even in `x`. Which
operation on the fields expresses this symmetry, so that the invariance of the equations under
it, and with uniqueness the symmetry of the solution, can be stated? (the equations of the
Euler part, used in step 1 of the Euler outline; question `bb-euler`)

## The idea

Chen and Hou, Part I (6.14), seek solutions of (6.13) with

```text
ω(x, y) = -ω(-x, y),   θ(x, y) = θ(-x, y),   φ(x, y) = -φ(-x, y).
```

Since `x = z / C_l`, this is the reflection class of the meridian fields (`u^θ` even,
`ω^θ` and `φ̃` odd in `z`, `Euler.Cylinder.HasReflectionSymmetry`). The reflection `z ↦ -z`
of the meridian plane is `x ↦ -x` in the wall and rescaled coordinates, and the rescaling
commutes with it. Together with the reflection invariance of the meridian system
(`Euler.Cylinder.SatisfiesMeridianSystemOn.reflect`) this is the sense in which the class is
preserved by the equations; preservation in time of the class of the data needs uniqueness of
solutions in addition. A triple of fields is in the class (6.14) exactly when it is equal to
its reflected triple.

## Main results

* `reflect`: `(θ, ω, φ) ↦ (θ ∘ σ, -ω ∘ σ, -φ ∘ σ)` for `σ(x, y) = (-x, y)` (definition). The
  module has no theorem.

## Relations

The module uses the fields `Boussinesq.VorticityStreamFields` and the coordinate reflection of
PDEAtlas.

`Interfaces/WellPosedness.lean` proves that the class of solutions near the wall is invariant
under `reflect` (`IsWallSolutionOn.reflect`, `HasWallSlicesOn.reflect`,
`hasInitialData_reflect`) and, with uniqueness, that a solution with `ω₀` odd and `θ₀` even
stays in the reflection class (`WallWellPosedness.isTangentiallyOdd_and_isTangentiallyEven`).

## What stays open

Nothing is proved in this module. That the rescaling commutes with the reflection is not stated
as a theorem here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.5) and (6.14).
-/

@[expose] public section

namespace Euler.BoundaryBlowup

open EuclideanSpace
open Boussinesq PDE.Common PDE.Representations.Similarity

set_option linter.missingDocs true

noncomputable section

/-- The reflected triple `(θ ∘ σ, -ω ∘ σ, -φ ∘ σ)` for `σ(x, y) = (-x, y)`. -/
def reflect (fields : VorticityStreamFields) : VorticityStreamFields where
  vorticity := fun y t ↦ -fields.vorticity (coordinateReflection (0 : Fin 2) y) t
  temperature := fun y t ↦ fields.temperature (coordinateReflection (0 : Fin 2) y) t
  streamFunction := fun y t ↦ -fields.streamFunction (coordinateReflection (0 : Fin 2) y) t

end

end Euler.BoundaryBlowup
