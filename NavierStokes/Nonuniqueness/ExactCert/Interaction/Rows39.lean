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
# The rows 468 to 479 of the interaction program of the November fields

## Motivation

Do the rows `468 ≤ a < 480` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_468` to `row_479`, `rows_468` (one example, the November data).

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

/-- At the node `468π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 468`. -/
theorem row_468 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 468) (cosW 606 trigTableLiteral606 468) 468
    (rowBound 468) = true := by
  cega

/-- At the node `469π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 469`. -/
theorem row_469 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 469) (cosW 606 trigTableLiteral606 469) 469
    (rowBound 469) = true := by
  cega

/-- At the node `470π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 470`. -/
theorem row_470 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 470) (cosW 606 trigTableLiteral606 470) 470
    (rowBound 470) = true := by
  cega

/-- At the node `471π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 471`. -/
theorem row_471 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 471) (cosW 606 trigTableLiteral606 471) 471
    (rowBound 471) = true := by
  cega

/-- At the node `472π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 472`. -/
theorem row_472 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 472) (cosW 606 trigTableLiteral606 472) 472
    (rowBound 472) = true := by
  cega

/-- At the node `473π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 473`. -/
theorem row_473 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 473) (cosW 606 trigTableLiteral606 473) 473
    (rowBound 473) = true := by
  cega

/-- At the node `474π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 474`. -/
theorem row_474 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 474) (cosW 606 trigTableLiteral606 474) 474
    (rowBound 474) = true := by
  cega

/-- At the node `475π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 475`. -/
theorem row_475 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 475) (cosW 606 trigTableLiteral606 475) 475
    (rowBound 475) = true := by
  cega

/-- At the node `476π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 476`. -/
theorem row_476 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 476) (cosW 606 trigTableLiteral606 476) 476
    (rowBound 476) = true := by
  cega

/-- At the node `477π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 477`. -/
theorem row_477 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 477) (cosW 606 trigTableLiteral606 477) 477
    (rowBound 477) = true := by
  cega

/-- At the node `478π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 478`. -/
theorem row_478 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 478) (cosW 606 trigTableLiteral606 478) 478
    (rowBound 478) = true := by
  cega

/-- At the node `479π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 479`. -/
theorem row_479 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 479) (cosW 606 trigTableLiteral606 479) 479
    (rowBound 479) = true := by
  cega

/-- The rows `468 ≤ a < 480` pass their checks. -/
theorem rows_468 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    468 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_468⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_469⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_470⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_471⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_472⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_473⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_474⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_475⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_476⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_477⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_478⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_479⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
