/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.CertCell.LocalModeWeak
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.CertCell.LocalRelationsA
public import NavierStokes.Unforced.CertCell.LocalRelationsTurnSide
public import NavierStokes.Unforced.CertCell.LocalRelationsB
public import NavierStokes.Unforced.FracCell.ParamRecover

/-!
# The true data of a local field satisfy all linear relations of a cell layout

The bound for one cell is proved for vectors that satisfy the linear relations of the cell layout,
so the data of an actual field have to satisfy them. The main result is
`Breakdown.CertCell.LocalField.localRelationsHold`: for every cell layout `L` and every locally
admissible tuple `x`, `∑ d, L.relationRow ρ d * L.trueData x d = 0` for every relation index `ρ`.
`NavierStokes.Unforced.CertCell.HarmonicRelations` uses it, and
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlux` uses `localCylinderFlux`.

## Motivation

The bound for one cell is proved for vectors that satisfy the linear relations of the cell
layout. So the data of an actual field must satisfy them. This module collects the ten
families of relations for fields without the class symmetry into one theorem. It serves the
cell calculus of the cell layer (question `unforced`).

## The idea

The index set of the relations of a layout is a sum of ten types, one per family: radial
coefficients, height coefficients, turn, trace, zero mode, radial side, height side, axis,
stream and side split. Each family is proved in one of three modules, some under hypotheses
on integrability, on the angular identity and on integration by parts. This module supplies
those hypotheses from the modules that prove them and splits the index by cases.

## Main results

* **all** `Breakdown.CertCell.LocalField.localRelationsHold`: the proposition
  `LocalRelationsHoldStatement`: for every cell layout `L` and every locally admissible tuple
  `x`, `∑ d, L.relationRow ρ d * L.trueData x d = 0` for every relation index `ρ`.
* **all** `Breakdown.CertCell.LocalField.localRelationsHold_of`: the same from the ten
  statements for the families.
* **all** `Breakdown.CertCell.LocalField.localCylinderFlux`: the proposition
  `LocalCylinderFluxStatement`, the vanishing total flux of the mode `n = 0` through the
  boundary of a cylinder `[0, R] × [z₁, z₂]`.
* **all** `Breakdown.CertCell.LocalField.localStripTrace` and
  `Breakdown.CertCell.LocalField.localAxisFlux`: the propositions `LocalStripTraceStatement`
  and `LocalAxisFluxStatement`, without hypotheses.

## Relations

The families are proved in `NavierStokes.Unforced.CertCell.LocalRelationsA`,
`NavierStokes.Unforced.CertCell.LocalRelationsB` and
`NavierStokes.Unforced.CertCell.LocalRelationsTurnSide`; their hypotheses come from
`NavierStokes.Unforced.CertCell.LocalModeWeak` and
`NavierStokes.Unforced.CertCell.LocalModeIntegrable`.
`NavierStokes.Unforced.CertCell.HarmonicRelations` applies
`Breakdown.CertCell.LocalField.localRelationsHold` to the cosine and sine harmonics of a
periodic field, and `NavierStokes.Unforced.CertCell.RowsMatchKeyFlux` uses
`Breakdown.CertCell.LocalField.localCylinderFlux`.

## What stays open

Nothing: the relations are proved for every cell layout and every locally admissible tuple.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

/-- If the ten statements for the families of relation rows hold, then every relation row of a cell
layout annihilates the true data. That is, `LocalRelationsHoldStatement` holds:
`∑ d, L.relationRow ρ d * L.trueData x d = 0` for every layout `L`, every locally admissible `x` and
every relation index `ρ`. The ten hypotheses are `LocalRelRadialCoefStatement`,
`LocalRelHeightCoefStatement`, `LocalRelTurnStatement`, `LocalRelTraceStatement`,
`LocalRelZeroModeStatement`, `LocalRelRadialSideStatement`, `LocalRelHeightSideStatement`,
`LocalRelAxisStatement`, `LocalRelStreamStatement` and `LocalRelSideSplitStatement`. -/
theorem localRelationsHold_of (h1 : LocalRelRadialCoefStatement) (h2 : LocalRelHeightCoefStatement)
    (h3 : LocalRelTurnStatement) (h4 : LocalRelTraceStatement) (h5 : LocalRelZeroModeStatement)
    (h6 : LocalRelRadialSideStatement) (h7 : LocalRelHeightSideStatement) (h8 : LocalRelAxisStatement)
    (h9 : LocalRelStreamStatement) (h10 : LocalRelSideSplitStatement) : LocalRelationsHoldStatement := by
  intro k N c K S B L hL x hx ρ
  rcases ρ with ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ
  · exact h1 c K S B L hL x hx ρ
  · exact h2 c K S B L hL x hx ρ
  · exact h3 c K S B L hL x hx ρ
  · exact h4 c K S B L hL x hx ρ
  · exact h5 c K S B L hL x hx ρ
  · exact h6 c K S B L hL x hx ρ
  · exact h7 c K S B L hL x hx ρ
  · exact h8 c K S B L hL x hx ρ
  · exact h9 c K S B L hL x hx ρ
  · exact h10 c K S B L hL x hx ρ

theorem localStripTrace : LocalStripTraceStatement :=
  localStripTrace_of localModeStripIntegrable

/-- For the mode `n = 0` of a local field, the total flux through the boundary of a cylinder
`[0, R] × [z₁, z₂]` is zero. The flux through the side `r = R` plus the flux through the top minus
the flux through the bottom vanishes, with the fluxes written as the strip moments
`radialStripMoment` and `heightStripMoment`, for `0 < R` and `z₁ < z₂`. The proof is
`localCylinderFlux_of` applied to `localModeStripIntegrable`, `localAngularMode` and
`localStripTrace`. -/
theorem localCylinderFlux : LocalCylinderFluxStatement :=
  localCylinderFlux_of localModeStripIntegrable localAngularMode localStripTrace

theorem localAxisFlux : LocalAxisFluxStatement :=
  localAxisFlux_of localAxisModeIntegrable localAngularMode

/-- The true data of a locally admissible tuple satisfy every linear relation of a cell layout. For
every cell layout `L`, every `x` with `IsLocalAdmissible x` and every relation index `ρ`,
`∑ d, L.relationRow ρ d * L.trueData x d = 0`. The proof is `localRelationsHold_of` applied to the
ten families, with their hypotheses supplied by `localHeightModeIbp`, `localModeRadialWeak`,
`localModeIntegrable`, `localAngularMode`, `localAxisFlux`, `localCylinderFlux` and the other
integrability theorems. -/
theorem localRelationsHold : LocalRelationsHoldStatement :=
  localRelationsHold_of localRelRadialCoef (localRelHeightCoef_of localHeightModeIbp)
    (localRelTurn_of localModeIntegrable localAngularMode) localRelTrace localRelZeroMode
    (localRelRadialSide_of localModeRadialWeak) (localRelHeightSide_of localHeightModeIbp localModeIntegrable)
    (localRelAxis_of localAxisModeIntegrable localAxisFlux)
    (localRelStream_of localModeStripIntegrable localCylinderFlux)
    (localRelSideSplit_of localModeRectIntegrable)

end Breakdown.CertCell.LocalField
