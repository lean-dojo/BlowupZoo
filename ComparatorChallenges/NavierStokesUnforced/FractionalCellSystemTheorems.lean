/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The theorem of `FractionalCellSystemChallenge.lean`, stated on the definitions of the library

This file is not a file of the authors' package. It states the one theorem of
`FractionalCellSystemChallenge.lean`, with the same text, on the definitions of the library module
`NavierStokes.Unforced.FracCell.StatementDefs`, in the way the authors' file `CellLayerTheorems.lean`
states the theorems of `CellLayerChallenge.lean`. The configuration
`comparator-fractional-cell-system.json` compares this file with the solution module.

The reason is that a private name contains the name of its module. In
`FractionalCellSystemChallenge.lean` and in the library, proofs of index bounds inside six
definitions use auxiliary lemmas that Lean makes private to their module. So ten auxiliary
constants of the two modules differ in a name, and comparator, which compares constants symbol by
symbol, reports a mismatch between definitions that have the same text. The README of this folder
gives the counts and how to get them again.
-/

open scoped ContDiff ENNReal
open MeasureTheory Matrix Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellSystem

open SteadyCert Assembly Reduction GivenFields GivenModel Exterior Spectral CellAnalysis CellCoordinates CellFormula
open _root_.Breakdown.CellCert.Finite

theorem fractional_breakdown_of_cell_system {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k)
    (M : CellMesh) (MD : ModelData M k) (RD : RowData M N) (X : CellSystemData k N M)
    (h : CellSystemCondition c D A M MD RD X) :
    FractionalBreakdownOnSpace (501 / 500) ∧ FractionalBreakdownOnTorus (501 / 500) := by
  sorry

end CellSystem

end CellCert

end Breakdown

end
