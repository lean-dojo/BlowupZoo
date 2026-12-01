/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Kernel
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.RowBounds
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The rows 96 to 107 of the interaction program of the November fields

## Motivation

Do the rows `96 ≤ a < 108` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_96` to `row_107`, `rows_96` (one example, the November data).

## Relations

The program is `kernel` of `Kernel.lean`, an instance of level 8's
`FiniteRank.Laurent.LaurentKernel`. `Final.lean` joins the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At the node `96π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 96`. -/
theorem row_96 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 96) (cosW 606 trigTableLiteral606 96) 96
    (rowBound 96) = true := by
  cega

/-- At the node `97π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 97`. -/
theorem row_97 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 97) (cosW 606 trigTableLiteral606 97) 97
    (rowBound 97) = true := by
  cega

/-- At the node `98π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 98`. -/
theorem row_98 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 98) (cosW 606 trigTableLiteral606 98) 98
    (rowBound 98) = true := by
  cega

/-- At the node `99π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 99`. -/
theorem row_99 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 99) (cosW 606 trigTableLiteral606 99) 99
    (rowBound 99) = true := by
  cega

/-- At the node `100π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 100`. -/
theorem row_100 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 100) (cosW 606 trigTableLiteral606 100) 100
    (rowBound 100) = true := by
  cega

/-- At the node `101π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 101`. -/
theorem row_101 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 101) (cosW 606 trigTableLiteral606 101) 101
    (rowBound 101) = true := by
  cega

/-- At the node `102π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 102`. -/
theorem row_102 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 102) (cosW 606 trigTableLiteral606 102) 102
    (rowBound 102) = true := by
  cega

/-- At the node `103π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 103`. -/
theorem row_103 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 103) (cosW 606 trigTableLiteral606 103) 103
    (rowBound 103) = true := by
  cega

/-- At the node `104π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 104`. -/
theorem row_104 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 104) (cosW 606 trigTableLiteral606 104) 104
    (rowBound 104) = true := by
  cega

/-- At the node `105π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 105`. -/
theorem row_105 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 105) (cosW 606 trigTableLiteral606 105) 105
    (rowBound 105) = true := by
  cega

/-- At the node `106π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 106`. -/
theorem row_106 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 106) (cosW 606 trigTableLiteral606 106) 106
    (rowBound 106) = true := by
  cega

/-- At the node `107π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 107`. -/
theorem row_107 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 107) (cosW 606 trigTableLiteral606 107) 107
    (rowBound 107) = true := by
  cega

/-- The rows `96 ≤ a < 108` pass their checks. -/
theorem rows_96 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    96 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_96⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_97⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_98⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_99⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_100⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_101⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_102⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_103⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_104⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_105⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_106⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_107⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
