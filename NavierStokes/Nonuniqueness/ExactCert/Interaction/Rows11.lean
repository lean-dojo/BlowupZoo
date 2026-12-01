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
# The rows 132 to 143 of the interaction program of the November fields

## Motivation

Do the rows `132 ≤ a < 144` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_132` to `row_143`, `rows_132` (one example, the November data).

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

/-- At the node `132π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 132`. -/
theorem row_132 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 132) (cosW 606 trigTableLiteral606 132) 132
    (rowBound 132) = true := by
  cega

/-- At the node `133π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 133`. -/
theorem row_133 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 133) (cosW 606 trigTableLiteral606 133) 133
    (rowBound 133) = true := by
  cega

/-- At the node `134π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 134`. -/
theorem row_134 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 134) (cosW 606 trigTableLiteral606 134) 134
    (rowBound 134) = true := by
  cega

/-- At the node `135π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 135`. -/
theorem row_135 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 135) (cosW 606 trigTableLiteral606 135) 135
    (rowBound 135) = true := by
  cega

/-- At the node `136π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 136`. -/
theorem row_136 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 136) (cosW 606 trigTableLiteral606 136) 136
    (rowBound 136) = true := by
  cega

/-- At the node `137π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 137`. -/
theorem row_137 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 137) (cosW 606 trigTableLiteral606 137) 137
    (rowBound 137) = true := by
  cega

/-- At the node `138π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 138`. -/
theorem row_138 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 138) (cosW 606 trigTableLiteral606 138) 138
    (rowBound 138) = true := by
  cega

/-- At the node `139π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 139`. -/
theorem row_139 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 139) (cosW 606 trigTableLiteral606 139) 139
    (rowBound 139) = true := by
  cega

/-- At the node `140π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 140`. -/
theorem row_140 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 140) (cosW 606 trigTableLiteral606 140) 140
    (rowBound 140) = true := by
  cega

/-- At the node `141π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 141`. -/
theorem row_141 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 141) (cosW 606 trigTableLiteral606 141) 141
    (rowBound 141) = true := by
  cega

/-- At the node `142π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 142`. -/
theorem row_142 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 142) (cosW 606 trigTableLiteral606 142) 142
    (rowBound 142) = true := by
  cega

/-- At the node `143π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 143`. -/
theorem row_143 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 143) (cosW 606 trigTableLiteral606 143) 143
    (rowBound 143) = true := by
  cega

/-- The rows `132 ≤ a < 144` pass their checks. -/
theorem rows_132 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    132 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_132⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_133⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_134⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_135⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_136⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_137⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_138⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_139⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_140⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_141⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_142⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_143⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
