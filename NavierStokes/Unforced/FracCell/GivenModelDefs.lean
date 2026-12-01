/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.FracCell.FormulaDefs
public import NavierStokes.Unforced.FracCell.MeshDefs
public import NavierStokes.Unforced.FracCell.SpectralDefs
public import NavierStokes.Unforced.FracCell.ReductionLossDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Definitions for the model on the mesh: regular centre, signs and turn modes of rows

## Motivation

The modules on the model of the fractional cell system share a few small definitions that are
not in the statement module: the regularity asked of the centre field of the cell data, and
two quantities attached to a row of the row data. This module defines them. It serves the step
from a cell system to the cell certificate in the analogue with fractional dissipation
(question `unforced`).

## The idea

The cell data contain a field `c.centre` with a second derivative field `c.centreSecond`; the
model velocity is compared with it on the region of the cells. `IsCentreRegular` asks that the
centre is `C¹` and that the second derivative field is measurable and symmetric. A row of the
row data has a harmonic and a flag `positive`; rows with a harmonic other than zero come in
pairs. The sign of a row is `1` or `-1` according to the flag, and its turn mode is the sign
times `m` times the harmonic, where `m` is the order of the symmetry.

## Main results

* **definition** `Breakdown.CellCert.GivenModel.IsCentreRegular`: `c.centre` is `C¹`,
  `c.centreSecond` is measurable, and `c.centreSecond y u w = c.centreSecond y w u` for all
  `y`, `u`, `w`.
* **definition** `Breakdown.CellCert.GivenModel.RowData.pairSign`: `1` if the row is positive,
  `-1` otherwise.
* **definition** `Breakdown.CellCert.GivenModel.RowData.turnMode`: the integer
  `± m · R.harmonic a`, with the sign of the row.

The module has only definitions.

## Relations

The module imports the definition modules `NavierStokes.Unforced.FracCell.CellDataDefs`,
`NavierStokes.Unforced.FracCell.FormulaDefs`, `NavierStokes.Unforced.FracCell.MeshDefs`,
`NavierStokes.Unforced.FracCell.SpectralDefs`,
`NavierStokes.Unforced.FracCell.ReductionLossDefs` and
`NavierStokes.Unforced.FracCell.StatementDefs`. `IsCentreRegular` is used by
`NavierStokes.Unforced.FracCell.GivenModelCover`,
`NavierStokes.Unforced.FracCell.GivenModelModel`,
`NavierStokes.Unforced.FracCell.CellSystemFinalDefs`,
`NavierStokes.Unforced.FracCell.FinalChain` and
`NavierStokes.Unforced.FracCell.SystemBridgeSumWeights`; `pairSign` by
`NavierStokes.Unforced.FracCell.GivenModelMixClauses` and the modules on rows; `turnMode` by
`NavierStokes.Unforced.FracCell.CellSystemDefs`,
`NavierStokes.Unforced.FracCell.GivenModelRowTurn` and
`NavierStokes.Unforced.FracCell.SystemBridgeRowTurn`.

## What stays open

Nothing: the module only defines. It does not show that given cell data satisfy
`IsCentreRegular`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenModel

open SteadyCert CellAnalysis

namespace CellMesh

variable (M : CellMesh)

end CellMesh

namespace ModelData

variable {M : CellMesh} {k : ℕ} (D : ModelData M k) (m : ℕ)

end ModelData

structure IsCentreRegular {k N : ℕ} (c : FracCellData k N) : Prop where
  smooth : ContDiff ℝ 1 c.centre
  second_measurable : AEStronglyMeasurable c.centreSecond volume
  second_symm : ∀ y (u w : Space), c.centreSecond y u w = c.centreSecond y w u

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis

namespace RowData

variable {M : CellMesh} {N : ℕ} (R : RowData M N) (m : ℕ)

open Classical in
def pairSign (a : Fin N) : ℝ := if R.positive a then 1 else -1

def turnMode (a : Fin N) : ℤ := (if R.positive a then 1 else -1) * ((m : ℤ) * (R.harmonic a : ℤ))

end RowData

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis CellFormula

end GivenModel

end CellCert

end Breakdown
