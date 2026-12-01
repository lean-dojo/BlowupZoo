/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpand

/-!
# The expansion of the stretch term of a cell, in the form the potential stage uses

One part of the potential stage is the expansion of the stretch term of a cell, stated without a
hypothesis on the symmetry class. The one theorem,
`Breakdown.CertCell.Assembly.stretchExpansionHolds`, says that for regular data under
`PotentialConditions` the integral of the mean stretch over a cell with the weight `r` equals
`trueStretch` at the true profiles. It is
`Breakdown.CertCell.Assembly.stretchExpansion_of_modeClass` with the mode class taken from
`AssemblyRegular`, and `Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge` uses it.

## Motivation

The potential stage takes the expansion of the stretch term of a cell as one of its thirteen
parts, stated without a hypothesis on the symmetry class. This module closes that part. It
serves the cell layer (question `unforced`), in the assembly of the form of one cell.

## The idea

The expansion is proved in `NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` for data
whose symmetry set is a mode class. The regularity hypothesis `AssemblyRegular` of the stage
contains this fact as the field `mode_class` of `FieldRegular`. The module passes it on.

## Main results

* **all** `Breakdown.CertCell.Assembly.stretchExpansionHolds`: the proposition
  `StretchExpansionHolds`. For regular data whose cell states lie in the class `S`
  (`CellStatesIn`), under `PotentialConditions`, for every cell tuple, the integral of the
  mean stretch over the cell with the weight `r` equals `trueStretch` over the harmonic
  labels at the true profiles.

The module has only this theorem.

## Relations

It applies `Breakdown.CertCell.Assembly.stretchExpansion_of_modeClass`. The proposition
`Breakdown.CertCell.Assembly.StretchExpansionHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` uses the theorem in
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge`.

## What stays open

Nothing beyond the hypotheses of the statement: regular data and the conditions of the
potential stage.
-/

@[expose] public section

namespace Breakdown

namespace CertCell

namespace Assembly

/-- The proposition `StretchExpansionHolds`. For regular data whose cell states lie in the class `S`
(`CellStatesIn`), under `PotentialConditions`, for every cell tuple, the integral of the mean
stretch over the cell with the weight `r` equals `trueStretch` over the harmonic labels at the true
profiles. -/
theorem stretchExpansionHolds : StretchExpansionHolds :=
  fun D R A P states _ hreg htrue hchk => stretchExpansion_of_modeClass D R A P states hreg htrue hchk hreg.field.mode_class

end Assembly

end CertCell

end Breakdown
