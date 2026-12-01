/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeFieldClass
public import NavierStokes.Unforced.CertCell.ShapeKeyFlip

/-!
# A shape field is in its symmetry class: the statement closed

The invariance of a shape field under the flip and under the rotations of its symmetry class was
reduced to the flip rule `KeyFlip` for key vectors, and that rule is proved in its own module.
`Breakdown.CertCell.GivenShape.fieldClassInvariant_holds` combines the two and gives
`FieldClassInvariant` for all valid shape data, without hypotheses. The proof is
`fieldClassInvariant_of_keyFlip` applied to `keyFlip_holds`.
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the theorem, also as an input of
`Breakdown.CertCell.GivenShape.actuatorShape_of`.

## Motivation

The invariance of a field defined from shape data under the flip and under the rotations
of its class was reduced to the flip rule for key vectors. This module combines the two.
It serves the given field and the actuators of the cell layer (question `unforced`).

## The idea

The flip rule `KeyFlip` for key vectors is proved in its own module. Feeding it into the
reduction gives `FieldClassInvariant` without hypotheses.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldClassInvariant_holds`: the proposition
  `FieldClassInvariant`. For valid shape parameters `P` and valid time field data `D`, the
  field `shapeInfoField P D` commutes with the flip, with the shift by half a period
  combined with the rotation by `π/P.azimuthOrder` about the axis, and with the rotation by
  `2π/P.azimuthOrder`.

## Relations

The proof is `Breakdown.CertCell.GivenShape.fieldClassInvariant_of_keyFlip` of
`NavierStokes.Unforced.CertCell.ShapeFieldClass` applied to
`Breakdown.CertCell.GivenShape.keyFlip_holds` of
`NavierStokes.Unforced.CertCell.ShapeKeyFlip`. The theorem is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing: the statement holds for all valid shape data.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- The proposition `FieldClassInvariant`. For valid shape parameters `P` and valid time field data
`D`, the field `shapeInfoField P D` commutes with the flip, with the shift by half a period combined
with the rotation by `π/P.azimuthOrder` about the axis, and with the rotation by
`2π/P.azimuthOrder`. -/
theorem fieldClassInvariant_holds : FieldClassInvariant :=
  fieldClassInvariant_of_keyFlip keyFlip_holds

end GivenShape

end CertCell

end Breakdown
