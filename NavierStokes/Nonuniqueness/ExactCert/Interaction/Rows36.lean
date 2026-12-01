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
# The rows 432 to 443 of the interaction program of the November fields

## Motivation

Do the rows `432 ≤ a < 444` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_432` to `row_443`, `rows_432` (one example, the November data).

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

/-- At the node `432π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 432`. -/
theorem row_432 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 432) (cosW 606 trigTableLiteral606 432) 432
    (rowBound 432) = true := by
  cega

/-- At the node `433π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 433`. -/
theorem row_433 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 433) (cosW 606 trigTableLiteral606 433) 433
    (rowBound 433) = true := by
  cega

/-- At the node `434π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 434`. -/
theorem row_434 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 434) (cosW 606 trigTableLiteral606 434) 434
    (rowBound 434) = true := by
  cega

/-- At the node `435π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 435`. -/
theorem row_435 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 435) (cosW 606 trigTableLiteral606 435) 435
    (rowBound 435) = true := by
  cega

/-- At the node `436π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 436`. -/
theorem row_436 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 436) (cosW 606 trigTableLiteral606 436) 436
    (rowBound 436) = true := by
  cega

/-- At the node `437π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 437`. -/
theorem row_437 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 437) (cosW 606 trigTableLiteral606 437) 437
    (rowBound 437) = true := by
  cega

/-- At the node `438π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 438`. -/
theorem row_438 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 438) (cosW 606 trigTableLiteral606 438) 438
    (rowBound 438) = true := by
  cega

/-- At the node `439π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 439`. -/
theorem row_439 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 439) (cosW 606 trigTableLiteral606 439) 439
    (rowBound 439) = true := by
  cega

/-- At the node `440π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 440`. -/
theorem row_440 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 440) (cosW 606 trigTableLiteral606 440) 440
    (rowBound 440) = true := by
  cega

/-- At the node `441π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 441`. -/
theorem row_441 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 441) (cosW 606 trigTableLiteral606 441) 441
    (rowBound 441) = true := by
  cega

/-- At the node `442π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 442`. -/
theorem row_442 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 442) (cosW 606 trigTableLiteral606 442) 442
    (rowBound 442) = true := by
  cega

/-- At the node `443π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 443`. -/
theorem row_443 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 443) (cosW 606 trigTableLiteral606 443) 443
    (rowBound 443) = true := by
  cega

/-- The rows `432 ≤ a < 444` pass their checks. -/
theorem rows_432 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    432 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_432⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_433⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_434⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_435⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_436⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_437⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_438⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_439⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_440⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_441⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_442⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_443⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
