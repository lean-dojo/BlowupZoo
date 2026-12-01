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
# The rows 372 to 383 of the interaction program of the November fields

## Motivation

Do the rows `372 ≤ a < 384` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_372` to `row_383`, `rows_372` (one example, the November data).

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

/-- At the node `372π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 372`. -/
theorem row_372 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 372) (cosW 606 trigTableLiteral606 372) 372
    (rowBound 372) = true := by
  cega

/-- At the node `373π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 373`. -/
theorem row_373 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 373) (cosW 606 trigTableLiteral606 373) 373
    (rowBound 373) = true := by
  cega

/-- At the node `374π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 374`. -/
theorem row_374 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 374) (cosW 606 trigTableLiteral606 374) 374
    (rowBound 374) = true := by
  cega

/-- At the node `375π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 375`. -/
theorem row_375 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 375) (cosW 606 trigTableLiteral606 375) 375
    (rowBound 375) = true := by
  cega

/-- At the node `376π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 376`. -/
theorem row_376 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 376) (cosW 606 trigTableLiteral606 376) 376
    (rowBound 376) = true := by
  cega

/-- At the node `377π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 377`. -/
theorem row_377 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 377) (cosW 606 trigTableLiteral606 377) 377
    (rowBound 377) = true := by
  cega

/-- At the node `378π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 378`. -/
theorem row_378 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 378) (cosW 606 trigTableLiteral606 378) 378
    (rowBound 378) = true := by
  cega

/-- At the node `379π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 379`. -/
theorem row_379 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 379) (cosW 606 trigTableLiteral606 379) 379
    (rowBound 379) = true := by
  cega

/-- At the node `380π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 380`. -/
theorem row_380 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 380) (cosW 606 trigTableLiteral606 380) 380
    (rowBound 380) = true := by
  cega

/-- At the node `381π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 381`. -/
theorem row_381 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 381) (cosW 606 trigTableLiteral606 381) 381
    (rowBound 381) = true := by
  cega

/-- At the node `382π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 382`. -/
theorem row_382 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 382) (cosW 606 trigTableLiteral606 382) 382
    (rowBound 382) = true := by
  cega

/-- At the node `383π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 383`. -/
theorem row_383 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 383) (cosW 606 trigTableLiteral606 383) 383
    (rowBound 383) = true := by
  cega

/-- The rows `372 ≤ a < 384` pass their checks. -/
theorem rows_372 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    372 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_372⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_373⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_374⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_375⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_376⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_377⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_378⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_379⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_380⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_381⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_382⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_383⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
