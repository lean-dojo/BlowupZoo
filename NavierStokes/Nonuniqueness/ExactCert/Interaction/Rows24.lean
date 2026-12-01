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
# The rows 288 to 299 of the interaction program of the November fields

## Motivation

Do the rows `288 ≤ a < 300` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_288` to `row_299`, `rows_288` (one example, the November data).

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

/-- At the node `288π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 288`. -/
theorem row_288 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 288) (cosW 606 trigTableLiteral606 288) 288
    (rowBound 288) = true := by
  cega

/-- At the node `289π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 289`. -/
theorem row_289 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 289) (cosW 606 trigTableLiteral606 289) 289
    (rowBound 289) = true := by
  cega

/-- At the node `290π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 290`. -/
theorem row_290 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 290) (cosW 606 trigTableLiteral606 290) 290
    (rowBound 290) = true := by
  cega

/-- At the node `291π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 291`. -/
theorem row_291 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 291) (cosW 606 trigTableLiteral606 291) 291
    (rowBound 291) = true := by
  cega

/-- At the node `292π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 292`. -/
theorem row_292 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 292) (cosW 606 trigTableLiteral606 292) 292
    (rowBound 292) = true := by
  cega

/-- At the node `293π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 293`. -/
theorem row_293 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 293) (cosW 606 trigTableLiteral606 293) 293
    (rowBound 293) = true := by
  cega

/-- At the node `294π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 294`. -/
theorem row_294 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 294) (cosW 606 trigTableLiteral606 294) 294
    (rowBound 294) = true := by
  cega

/-- At the node `295π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 295`. -/
theorem row_295 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 295) (cosW 606 trigTableLiteral606 295) 295
    (rowBound 295) = true := by
  cega

/-- At the node `296π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 296`. -/
theorem row_296 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 296) (cosW 606 trigTableLiteral606 296) 296
    (rowBound 296) = true := by
  cega

/-- At the node `297π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 297`. -/
theorem row_297 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 297) (cosW 606 trigTableLiteral606 297) 297
    (rowBound 297) = true := by
  cega

/-- At the node `298π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 298`. -/
theorem row_298 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 298) (cosW 606 trigTableLiteral606 298) 298
    (rowBound 298) = true := by
  cega

/-- At the node `299π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 299`. -/
theorem row_299 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 299) (cosW 606 trigTableLiteral606 299) 299
    (rowBound 299) = true := by
  cega

/-- The rows `288 ≤ a < 300` pass their checks. -/
theorem rows_288 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    288 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_288⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_289⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_290⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_291⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_292⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_293⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_294⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_295⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_296⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_297⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_298⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_299⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
