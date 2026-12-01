/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The coordinates of a cell: the conditions that link its matrix to the exact formula

## Motivation

The bound for one cell compares the matrix of the cell, which acts on the moments of a
perturbation, with the cell form. The comparison passes through finitely many real
coordinates of the data of the cell. This module defines what the coordinates of a cell must
satisfy for that passage (`IsCellCoords`). It serves the analogue with fractional dissipation,
and the cell layer of the unforced chain reaches it too (question `unforced`).

## The idea

A `CellCoords` has a layout of the data of the cell, a parametrization of the data that
satisfy the linear relations, a gauge specification for the pressure with two gauge
functionals, a linear map `Tmap` from the slots of the split to the skeleton coordinates, and a
real matrix `given`. The seventeen conditions of `IsCellCoords` fall into groups. The layout is
a valid pressure layout, the parametrization is valid and closed under the conjugation of the
data, and the rows have the row shape, with mode traces on the segments of the layout that are
polynomials in the span of the test functions of the segment. The gauge functionals are linear
on admissible tuples, differ by the gauge jump across the edge, and make the shifted data
vanish at the roots. The map `Tmap` sends the moments of an admissible tuple to the real parts
of its shifted data at the skeleton coordinates, divided by a preset scale, and it vanishes on
the free map. Two conditions are inequalities between matrices: `matrix_embedding` says
`quadValue (cellMatrix K₂) w ≤ 4π · splitVisc · quadValue given (restrictState w)` for every
vector `w`, and `given_le_exact` says that `given` at skeleton values `s` is at most the exact
formula at the expanded coordinates of `s` and of any interior values `ξ`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CellCoordinates.IsCellCoords`: the structure
  `IsCellCoords α c Sp K₂ K S B Cl R C` with the seventeen fields `visc_pos`, `given_symm`,
  `layout_valid`, `param_valid`, `param_conj_closed`, `rows_shape`, `row_traces`,
  `row_normal_traces`, `gauge_spec`, `gauge_linear`, `edge_jump`, `root_zero`, `skeleton_slot`,
  `skeleton_free`, `matrix_embedding`, `far_low` and `given_le_exact`.

## Relations

The module imports `NavierStokes.Unforced.FracCell.FormulaDefs` and
`NavierStokes.Unforced.FracCell.StatementDefs`, and is imported by
`NavierStokes.Unforced.FracCell.CellSystemDefs`, `NavierStokes.Unforced.FracCell.MeshDefs` and
`NavierStokes.Unforced.FracCell.StCoordsProof`. The structure is a hypothesis of
`Breakdown.CellCert.CellCoordinates.cellBound_closed` and is used in
`NavierStokes.Unforced.FracCell.CellMatrixBound`,
`NavierStokes.Unforced.FracCell.CellSystemFinalDefs` and
`NavierStokes.Unforced.FracCell.FinalChain`.

## What stays open

Nothing is proved here. The conditions are hypotheses of the bound for one cell. The two
matrix inequalities are conditions on finite matrices, for all real vectors.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

namespace CellCoords

variable {k slots : ℕ} (C : CellCoords k slots)

end CellCoords

structure IsCellCoords (α : ℝ) {k N : ℕ} (c : FracCellData k N) (Sp : CellSplit k N) (K₂ : Fin Sp.cellCount)
    (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (R : CellRows N Sp.slots k)
    (C : CellCoords k Sp.slots) : Prop where
  visc_pos : 0 < c.splitVisc
  given_symm : C.given.IsSymm
  layout_valid : IsPressureLayout c K S B C.layout
  param_valid : IsCellParam C.layout C.param C.selection
  param_conj_closed : ∀ d, (d ∈ C.param.skeleton ↔ C.layout.conjDatum d ∈ C.param.skeleton) ∧
    (d ∈ C.param.solvedSet ↔ C.layout.conjDatum d ∈ C.param.solvedSet)
  rows_shape : IsRowShape c K S R
  row_traces : ∀ a ∈ R.rowSet, ∀ s n i, ∃ Pl : ℝ → ℂ,
    (∃ cf : Fin (C.layout.degSide + 1) → ℂ, ∀ t, Pl t = ∑ d, cf d * ((C.layout.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((C.layout.segment s).radial → p.1 = (C.layout.segment s).level → rowModeVec c a n p i = Pl p.2) ∧
        (¬ (C.layout.segment s).radial → p.2 = (C.layout.segment s).level → rowModeVec c a n p i = Pl p.1)
  row_normal_traces : ∀ a ∈ R.rowSet, ∀ s n, ∃ Pl : ℝ → ℂ,
    (∃ cf : Fin C.layout.degSide → ℂ, ∀ t, Pl t = ∑ d, cf d * ((C.layout.presSegment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((C.layout.presSegment s).radial → p.1 = (C.layout.presSegment s).level →
          rowModeVec c a n p 0 = Pl p.2) ∧
        (¬ (C.layout.presSegment s).radial → p.2 = (C.layout.presSegment s).level → rowModeVec c a n p 2 = Pl p.1)
  gauge_spec : IsGaugeSpec C.layout C.gaugeSpec
  gauge_linear : ∀ (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
    C.gaugeLeft (a • x + b • y) = a * C.gaugeLeft x + b * C.gaugeLeft y ∧
      C.gaugeRight (a • x + b • y) = a * C.gaugeRight x + b * C.gaugeRight y
  edge_jump : ∀ e, C.gaugeSpec.edge = some e → ∀ x, IsAdmissible c x →
    C.gaugeRight x = C.gaugeLeft x + C.layout.gaugeJump C.gaugeSpec x
  root_zero : ∀ r ∈ C.gaugeSpec.roots, ∀ x, IsAdmissible c x → C.layout.rootShifted C.gaugeLeft C.gaugeRight x r = 0
  skeleton_slot : ∀ x, IsAdmissible c x → ∀ j, ∑ i, C.Tmap j i * Sp.moment x i =
    C.layout.realPart (C.layout.shiftedData (C.layout.gaugeShiftOf C.gaugeLeft C.gaugeRight) x) ((systemSkeletonCoords C.layout C.param).equivFin.symm j).1 /
      presetScale C.layout c.splitVisc ((systemSkeletonCoords C.layout C.param).equivFin.symm j).1.1
  skeleton_free : ∀ j i, ∑ l, C.Tmap j l * Sp.freeMap l i = 0
  matrix_embedding : ∀ w : Fin Sp.slots ⊕ Fin k → ℝ,
    quadValue (Sp.cellMatrix K₂) w ≤
      4 * Real.pi * c.splitVisc * quadValue C.given (C.restrictState c.splitVisc Sp.kappaSlot w)
  far_low : R.farSupport ⊆ lowSupport S
  given_le_exact : ∀ (s : Fin (systemSkeletonCoords C.layout C.param).card → ℝ)
    (ξ : Fin (systemInteriorCoords C.layout C.param).card → ℝ) (κ' ζ' : Fin k → ℝ),
    quadValue C.given (Sum.elim s (Sum.elim κ' ζ')) ≤
      quadValue ((C.formula c K S B Cl R α).exactFormula c K B R)
        (Sum.elim (fun i => expandedCoords C.layout C.param c.splitVisc s ξ (Sum.inl i))
          (Sum.elim (fun j => expandedCoords C.layout C.param c.splitVisc s ξ (Sum.inr j)) (Sum.elim κ' ζ')))

end CellCoordinates

end CellCert

end Breakdown
