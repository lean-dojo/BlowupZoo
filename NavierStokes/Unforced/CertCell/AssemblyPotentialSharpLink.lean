/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharpAbsorb
public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharpRegular

/-!
# The sharp stage, closed

The sharp stage follows from two auxiliary propositions, the split of the absorb amount and the
regularity of the terms, and both are supplied here. The main result is
`Breakdown.CertCell.Assembly.sharpStageHolds`: the proposition `SharpStageHolds`, which for regular
data under `PotentialConditions` bounds the stretch term of the other profiles from below by leaf
and charge terms. `NavierStokes.Unforced.CertCell.AssemblyPotentialLink` uses it in
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge`.

## Motivation

The sharp stage is proved from two auxiliary propositions, the split of the absorb amount
and the regularity of the terms. This module supplies both and so closes the stage, one of
the thirteen parts of the potential stage. It serves the cell layer (question `unforced`),
in the assembly of the form of one cell.

## The idea

There is no new argument. The split of the absorb amount is the theorem of
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpAbsorb`, restated as the proposition
that the stage expects. The regularity statement is proved in
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpRegular`. Both are passed to the
theorem that derives the stage.

## Main results

* **all** `Breakdown.CertCell.Assembly.sharpStageHolds`: the proposition `SharpStageHolds`.
  For regular data with finite pieces whose cell states lie in the class `S`
  (`CellStatesIn`), under `PotentialConditions` and `LowTailSplit`, for every cell tuple,
  the stretch term of the other profiles plus their leaf pairing plus `stretchChargeAmount`
  is at least the box pair amount of the other profiles of the resolved modes minus the
  absorb amounts of the band part and of the tails.
* **all** `Breakdown.CertCell.Assembly.absorbSplitStatement`: the proposition
  `Internal.Sharp.AbsorbSplitStatement`.

## Relations

The module applies `Breakdown.CertCell.Assembly.Internal.Sharp.sharpStageHolds_of` to
`Breakdown.CertCell.Assembly.absorbSplitStatement` and
`Breakdown.CertCell.Assembly.Internal.Sharp.sharpRegular`; the first comes from
`Breakdown.CertCell.Assembly.Internal.Sharp.absorb_split`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` uses
`Breakdown.CertCell.Assembly.sharpStageHolds` in
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge`.

## What stays open

Nothing beyond the hypotheses of the stage: regular data and `PotentialConditions`, which a
cell system supplies.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

/-- The absorb amount of the other profiles is that of the band part plus that of the tails. This is
the proposition `Internal.Sharp.AbsorbSplitStatement`, for regular data with `PotentialConditions`
and `LowTailSplit` and every cell tuple. The proof is `Internal.Sharp.absorb_split` applied to the
data. -/
theorem absorbSplitStatement : Internal.Sharp.AbsorbSplitStatement := by
  intro k C nE nM D R A P states hreg htrue hchk hLT K q v G H g κ F Pg ht ζ η
  exact Internal.Sharp.absorb_split D R A P hreg htrue hchk hLT K q v G H g κ F Pg ht ζ η

/-- The stretch term of the other profiles is bounded below by leaf and charge terms
(`SharpStageHolds`). For regular data with finite pieces whose cell states lie in the class `S`,
under `PotentialConditions` and `LowTailSplit`, and for every cell tuple, the stretch term of the
other profiles plus their leaf pairing plus `stretchChargeAmount` is at least the box pair amount of
the other profiles of the resolved modes minus the absorb amounts of the band part and of the tails.
The proof is `Internal.Sharp.sharpStageHolds_of` applied to `absorbSplitStatement` and
`Internal.Sharp.sharpRegular`. -/
theorem sharpStageHolds : SharpStageHolds :=
  Internal.Sharp.sharpStageHolds_of absorbSplitStatement Internal.Sharp.sharpRegular

end Assembly

end CertCell

end Breakdown
