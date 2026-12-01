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
# The rows 252 to 263 of the interaction program of the November fields

## Motivation

Do the rows `252 ≤ a < 264` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_252` to `row_263`, `rows_252` (one example, the November data).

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

/-- At the node `252π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 252`. -/
theorem row_252 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 252) (cosW 606 trigTableLiteral606 252) 252
    (rowBound 252) = true := by
  cega

/-- At the node `253π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 253`. -/
theorem row_253 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 253) (cosW 606 trigTableLiteral606 253) 253
    (rowBound 253) = true := by
  cega

/-- At the node `254π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 254`. -/
theorem row_254 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 254) (cosW 606 trigTableLiteral606 254) 254
    (rowBound 254) = true := by
  cega

/-- At the node `255π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 255`. -/
theorem row_255 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 255) (cosW 606 trigTableLiteral606 255) 255
    (rowBound 255) = true := by
  cega

/-- At the node `256π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 256`. -/
theorem row_256 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 256) (cosW 606 trigTableLiteral606 256) 256
    (rowBound 256) = true := by
  cega

/-- At the node `257π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 257`. -/
theorem row_257 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 257) (cosW 606 trigTableLiteral606 257) 257
    (rowBound 257) = true := by
  cega

/-- At the node `258π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 258`. -/
theorem row_258 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 258) (cosW 606 trigTableLiteral606 258) 258
    (rowBound 258) = true := by
  cega

/-- At the node `259π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 259`. -/
theorem row_259 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 259) (cosW 606 trigTableLiteral606 259) 259
    (rowBound 259) = true := by
  cega

/-- At the node `260π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 260`. -/
theorem row_260 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 260) (cosW 606 trigTableLiteral606 260) 260
    (rowBound 260) = true := by
  cega

/-- At the node `261π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 261`. -/
theorem row_261 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 261) (cosW 606 trigTableLiteral606 261) 261
    (rowBound 261) = true := by
  cega

/-- At the node `262π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 262`. -/
theorem row_262 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 262) (cosW 606 trigTableLiteral606 262) 262
    (rowBound 262) = true := by
  cega

/-- At the node `263π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 263`. -/
theorem row_263 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 263) (cosW 606 trigTableLiteral606 263) 263
    (rowBound 263) = true := by
  cega

/-- The rows `252 ≤ a < 264` pass their checks. -/
theorem rows_252 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    252 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_252⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_253⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_254⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_255⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_256⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_257⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_258⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_259⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_260⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_261⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_262⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_263⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
