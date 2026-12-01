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
# The rows 264 to 275 of the interaction program of the November fields

## Motivation

Do the rows `264 ≤ a < 276` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_264` to `row_275`, `rows_264` (one example, the November data).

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

/-- At the node `264π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 264`. -/
theorem row_264 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 264) (cosW 606 trigTableLiteral606 264) 264
    (rowBound 264) = true := by
  cega

/-- At the node `265π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 265`. -/
theorem row_265 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 265) (cosW 606 trigTableLiteral606 265) 265
    (rowBound 265) = true := by
  cega

/-- At the node `266π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 266`. -/
theorem row_266 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 266) (cosW 606 trigTableLiteral606 266) 266
    (rowBound 266) = true := by
  cega

/-- At the node `267π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 267`. -/
theorem row_267 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 267) (cosW 606 trigTableLiteral606 267) 267
    (rowBound 267) = true := by
  cega

/-- At the node `268π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 268`. -/
theorem row_268 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 268) (cosW 606 trigTableLiteral606 268) 268
    (rowBound 268) = true := by
  cega

/-- At the node `269π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 269`. -/
theorem row_269 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 269) (cosW 606 trigTableLiteral606 269) 269
    (rowBound 269) = true := by
  cega

/-- At the node `270π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 270`. -/
theorem row_270 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 270) (cosW 606 trigTableLiteral606 270) 270
    (rowBound 270) = true := by
  cega

/-- At the node `271π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 271`. -/
theorem row_271 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 271) (cosW 606 trigTableLiteral606 271) 271
    (rowBound 271) = true := by
  cega

/-- At the node `272π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 272`. -/
theorem row_272 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 272) (cosW 606 trigTableLiteral606 272) 272
    (rowBound 272) = true := by
  cega

/-- At the node `273π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 273`. -/
theorem row_273 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 273) (cosW 606 trigTableLiteral606 273) 273
    (rowBound 273) = true := by
  cega

/-- At the node `274π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 274`. -/
theorem row_274 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 274) (cosW 606 trigTableLiteral606 274) 274
    (rowBound 274) = true := by
  cega

/-- At the node `275π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 275`. -/
theorem row_275 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 275) (cosW 606 trigTableLiteral606 275) 275
    (rowBound 275) = true := by
  cega

/-- The rows `264 ≤ a < 276` pass their checks. -/
theorem rows_264 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    264 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_264⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_265⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_266⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_267⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_268⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_269⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_270⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_271⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_272⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_273⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_274⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_275⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
