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
# The rows 360 to 371 of the interaction program of the November fields

## Motivation

Do the rows `360 ≤ a < 372` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_360` to `row_371`, `rows_360` (one example, the November data).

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

/-- At the node `360π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 360`. -/
theorem row_360 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 360) (cosW 606 trigTableLiteral606 360) 360
    (rowBound 360) = true := by
  cega

/-- At the node `361π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 361`. -/
theorem row_361 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 361) (cosW 606 trigTableLiteral606 361) 361
    (rowBound 361) = true := by
  cega

/-- At the node `362π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 362`. -/
theorem row_362 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 362) (cosW 606 trigTableLiteral606 362) 362
    (rowBound 362) = true := by
  cega

/-- At the node `363π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 363`. -/
theorem row_363 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 363) (cosW 606 trigTableLiteral606 363) 363
    (rowBound 363) = true := by
  cega

/-- At the node `364π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 364`. -/
theorem row_364 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 364) (cosW 606 trigTableLiteral606 364) 364
    (rowBound 364) = true := by
  cega

/-- At the node `365π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 365`. -/
theorem row_365 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 365) (cosW 606 trigTableLiteral606 365) 365
    (rowBound 365) = true := by
  cega

/-- At the node `366π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 366`. -/
theorem row_366 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 366) (cosW 606 trigTableLiteral606 366) 366
    (rowBound 366) = true := by
  cega

/-- At the node `367π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 367`. -/
theorem row_367 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 367) (cosW 606 trigTableLiteral606 367) 367
    (rowBound 367) = true := by
  cega

/-- At the node `368π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 368`. -/
theorem row_368 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 368) (cosW 606 trigTableLiteral606 368) 368
    (rowBound 368) = true := by
  cega

/-- At the node `369π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 369`. -/
theorem row_369 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 369) (cosW 606 trigTableLiteral606 369) 369
    (rowBound 369) = true := by
  cega

/-- At the node `370π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 370`. -/
theorem row_370 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 370) (cosW 606 trigTableLiteral606 370) 370
    (rowBound 370) = true := by
  cega

/-- At the node `371π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 371`. -/
theorem row_371 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 371) (cosW 606 trigTableLiteral606 371) 371
    (rowBound 371) = true := by
  cega

/-- The rows `360 ≤ a < 372` pass their checks. -/
theorem rows_360 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    360 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_360⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_361⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_362⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_363⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_364⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_365⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_366⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_367⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_368⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_369⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_370⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_371⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
