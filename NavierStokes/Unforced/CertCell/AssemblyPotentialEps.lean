/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialEpsCore
public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharpRegular

/-!
# The charges of the model errors on the resolved modes are paid by the leaves

On a cell the potential stage replaces the given field by a polynomial model and charges the errors
to the modes. The one theorem, `Breakdown.CertCell.Assembly.epsResolvedStage_holds`, says that under
`PotentialConditions` and `LowTailSplit` the error charges of the remainders of the resolved modes
are at most `boxPairAmount` of these remainders. `Breakdown.CertCell.potentialStage_closed` in
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes it to
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsResolved`.

## Motivation

The potential stage replaces the given field on a cell by a polynomial model and charges the
errors to the modes. For the resolved modes, the part of the charge that falls on the
remainder of a mode must be paid by the box pair penalty of the leaf. This module closes that
statement, one of the thirteen parts of the potential stage. It serves the cell layer
(question `unforced`), in the assembly of the form of one cell.

## The idea

The statement `EpsResolvedStage` is proved in
`NavierStokes.Unforced.CertCell.AssemblyPotentialEpsCore` from a regularity statement for the
profiles of the sharp stage. This module supplies that regularity statement, which is proved
in `NavierStokes.Unforced.CertCell.AssemblyPotentialSharpRegular`.

## Main results

* **all** `Breakdown.CertCell.Assembly.epsResolvedStage_holds`: the proposition
  `EpsResolvedStageHolds`. For regular data whose cell states lie in the class `S`
  (`CellStatesIn`), under `PotentialConditions` and `LowTailSplit`, for every cell tuple,
  the integrals over the cell of the charges `epsPartnerCharge` and `longPartnerCharge` of
  the remainders of the resolved modes are at most `boxPairAmount` of these remainders.

The module has only this theorem.

## Relations

It applies `Breakdown.CertCell.Assembly.epsResolvedStage_holds_of` to
`Breakdown.CertCell.Assembly.Internal.Sharp.sharpRegular`. The proposition
`Breakdown.CertCell.Assembly.EpsResolvedStageHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes the theorem to
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsResolved`.

## What stays open

The inequalities `eps_box` between the error charges and the constants of the leaves are
hypotheses, fields of `PotentialConditions`.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

/-- The proposition `EpsResolvedStageHolds`. For regular data whose cell states lie in the class `S`
(`CellStatesIn`), under `PotentialConditions` and `LowTailSplit`, for every cell tuple, the
integrals over the cell of the charges `epsPartnerCharge` and `longPartnerCharge` of the remainders
of the resolved modes add up to at most `boxPairAmount` of these remainders. The remainder of a mode
is `otherProfiles`, the true profile minus the upper profile of the cell state. -/
theorem epsResolvedStage_holds : EpsResolvedStageHolds :=
  epsResolvedStage_holds_of Internal.Sharp.sharpRegular

end Assembly

end CertCell

end Breakdown
