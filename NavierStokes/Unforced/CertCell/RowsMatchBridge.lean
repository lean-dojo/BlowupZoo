/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchKinds
public import NavierStokes.Unforced.CertCell.RowsMatchKeyData
public import NavierStokes.Unforced.CertCell.RowsMatchKeySplit
public import NavierStokes.Unforced.CertCell.RowsMatchKeyFlux
public import NavierStokes.Unforced.CertCell.RowsMatchKeyFlip
public import NavierStokes.Unforced.CertCell.RowsMatchNormalSegment

/-!
# The rows of the tree entry match the fields: the statement closed from four inputs

A row of the tree entry that is not unused, applied to the global data of a perturbation and a
pressure gradient, should give the shifted datum of its cell.
`Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` deduces this statement,
`RowsMatchFieldsHolds` with its nineteen hypotheses, from four inputs. They are the trace facts on
the plane `z = 0`, that a perturbation is a periodic field of second order, the harmonic lift, and
the independence of the traces from the strip used to compute them.
`Breakdown.CertCell.cellLayerParts_closed` in `NavierStokes.Unforced.CertCell.CellLayerClosed`
supplies the four inputs.

## Motivation

The proof that the rows of the tree entry reproduce the data of every perturbation is spread
over the modules of this family. This module puts the parts together. It serves the tree
certificate of the cell layer (question `unforced`).

## The idea

`rowsMatchFieldsHolds_of_parts` needs seven facts about the keys, which are the data shared
by neighbouring cells: the datum of a cell equals the value of its key, the value of a key
moves between a label, its opposite and its flip, a moment over a segment is additive over
tiles, the flux rule for the normal velocity, the match for side velocities, that a
perturbation is a periodic field of second order, and the identity for normal derivatives on
a segment. Each is proved in a module of this family from four inputs: the facts on traces
on the plane `z = 0`, the periodic second order property of a perturbation, the harmonic
lift, and the independence of the traces from the strip used to compute them.

## Main results

* **all** `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift`: from
  `PlanePairInternal.PlaneTraceFacts`, `PlaneFlipFacts.PeriodicSecondOrderHolds`,
  `HarmonicLiftStatement` and `HarmonicTraceIndependence D` for all cell layer data `D`, the
  proposition `RowsMatchFieldsHolds`: under its nineteen hypotheses on the data, the tree
  entry and the row entry, every row that is not unused, applied to the global data of a
  perturbation and a pressure gradient, gives the shifted datum of its cell.

## Relations

The proof calls `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_parts` with
`Breakdown.CertCell.Assembly.keyHeadMatch_holds`,
`Breakdown.CertCell.Assembly.keyEvalTransfer_holds`,
`Breakdown.CertCell.Assembly.keyPlaneFlip_holds`,
`Breakdown.CertCell.Assembly.keySplitAdditive_of_lift`,
`Breakdown.CertCell.Assembly.keyFluxHolds_of_lift`,
`Breakdown.CertCell.Assembly.sideVelocityKeyMatch_holds` and
`Breakdown.CertCell.SegmentNormal.normalSegmentHolds_of`. The result is used by
`NavierStokes.Unforced.CertCell.CellLayerClosed`, which supplies the four inputs.

## What stays open

The four inputs are hypotheses here; `NavierStokes.Unforced.CertCell.CellLayerClosed`
discharges them. The conclusion is still an implication from the conditions on the tree
entry and the row entry, which a cell system supplies.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCalculus

/-- The rows of the tree entry match the fields, `RowsMatchFieldsHolds`, given four inputs. The
inputs are `PlanePairInternal.PlaneTraceFacts`, `PlaneFlipFacts.PeriodicSecondOrderHolds`,
`HarmonicLiftStatement` and `HarmonicTraceIndependence D` for all cell layer data `D`. The proof is
`rowsMatchFieldsHolds_of_parts` applied to its seven facts, each obtained from these inputs, for
example by `keyHeadMatch_holds` and `keySplitAdditive_of_lift`. -/
theorem rowsMatchFieldsHolds_of_lift (hPF : PlanePairInternal.PlaneTraceFacts)
    (hPS : PlaneFlipFacts.PeriodicSecondOrderHolds) (hL : HarmonicLiftStatement)
    (hHT : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM), HarmonicTraceIndependence D) :
    RowsMatchFieldsHolds :=
  rowsMatchFieldsHolds_of_parts
    (fun D _ _ _ _ h => keyHeadMatch_holds (hHT D) h.cell_conditions h.rows.key_order)
    (fun _ _ _ T _ h => keyEvalTransfer_holds (keyPlaneFlip_holds hPF T.keyLayout h.rows.key_order))
    (fun D _ _ T _ _ => keySplitAdditive_of_lift hPS hL D T.keyLayout)
    (fun D _ _ _ _ _ => keyFluxHolds_of_lift hPS hL D)
    (fun D _ _ _ _ h => sideVelocityKeyMatch_holds (hHT D) h.cell_conditions h.rows.key_order)
    hPS
    (SegmentNormal.normalSegmentHolds_of hL hPS)

end Assembly

end CertCell

end Breakdown
