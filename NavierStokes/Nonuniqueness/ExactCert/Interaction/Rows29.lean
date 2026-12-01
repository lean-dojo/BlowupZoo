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
# The rows 348 to 359 of the interaction program of the November fields

## Motivation

Do the rows `348 ≤ a < 360` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_348` to `row_359`, `rows_348` (one example, the November data).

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

/-- At the node `348π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 348`. -/
theorem row_348 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 348) (cosW 606 trigTableLiteral606 348) 348
    (rowBound 348) = true := by
  cega

/-- At the node `349π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 349`. -/
theorem row_349 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 349) (cosW 606 trigTableLiteral606 349) 349
    (rowBound 349) = true := by
  cega

/-- At the node `350π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 350`. -/
theorem row_350 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 350) (cosW 606 trigTableLiteral606 350) 350
    (rowBound 350) = true := by
  cega

/-- At the node `351π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 351`. -/
theorem row_351 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 351) (cosW 606 trigTableLiteral606 351) 351
    (rowBound 351) = true := by
  cega

/-- At the node `352π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 352`. -/
theorem row_352 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 352) (cosW 606 trigTableLiteral606 352) 352
    (rowBound 352) = true := by
  cega

/-- At the node `353π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 353`. -/
theorem row_353 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 353) (cosW 606 trigTableLiteral606 353) 353
    (rowBound 353) = true := by
  cega

/-- At the node `354π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 354`. -/
theorem row_354 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 354) (cosW 606 trigTableLiteral606 354) 354
    (rowBound 354) = true := by
  cega

/-- At the node `355π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 355`. -/
theorem row_355 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 355) (cosW 606 trigTableLiteral606 355) 355
    (rowBound 355) = true := by
  cega

/-- At the node `356π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 356`. -/
theorem row_356 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 356) (cosW 606 trigTableLiteral606 356) 356
    (rowBound 356) = true := by
  cega

/-- At the node `357π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 357`. -/
theorem row_357 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 357) (cosW 606 trigTableLiteral606 357) 357
    (rowBound 357) = true := by
  cega

/-- At the node `358π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 358`. -/
theorem row_358 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 358) (cosW 606 trigTableLiteral606 358) 358
    (rowBound 358) = true := by
  cega

/-- At the node `359π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 359`. -/
theorem row_359 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 359) (cosW 606 trigTableLiteral606 359) 359
    (rowBound 359) = true := by
  cega

/-- The rows `348 ≤ a < 360` pass their checks. -/
theorem rows_348 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    348 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_348⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_349⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_350⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_351⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_352⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_353⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_354⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_355⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_356⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_357⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_358⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_359⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
