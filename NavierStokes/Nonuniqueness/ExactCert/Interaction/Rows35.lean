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
# The rows 420 to 431 of the interaction program of the November fields

## Motivation

Do the rows `420 ≤ a < 432` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_420` to `row_431`, `rows_420` (one example, the November data).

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

/-- At the node `420π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 420`. -/
theorem row_420 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 420) (cosW 606 trigTableLiteral606 420) 420
    (rowBound 420) = true := by
  cega

/-- At the node `421π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 421`. -/
theorem row_421 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 421) (cosW 606 trigTableLiteral606 421) 421
    (rowBound 421) = true := by
  cega

/-- At the node `422π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 422`. -/
theorem row_422 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 422) (cosW 606 trigTableLiteral606 422) 422
    (rowBound 422) = true := by
  cega

/-- At the node `423π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 423`. -/
theorem row_423 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 423) (cosW 606 trigTableLiteral606 423) 423
    (rowBound 423) = true := by
  cega

/-- At the node `424π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 424`. -/
theorem row_424 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 424) (cosW 606 trigTableLiteral606 424) 424
    (rowBound 424) = true := by
  cega

/-- At the node `425π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 425`. -/
theorem row_425 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 425) (cosW 606 trigTableLiteral606 425) 425
    (rowBound 425) = true := by
  cega

/-- At the node `426π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 426`. -/
theorem row_426 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 426) (cosW 606 trigTableLiteral606 426) 426
    (rowBound 426) = true := by
  cega

/-- At the node `427π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 427`. -/
theorem row_427 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 427) (cosW 606 trigTableLiteral606 427) 427
    (rowBound 427) = true := by
  cega

/-- At the node `428π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 428`. -/
theorem row_428 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 428) (cosW 606 trigTableLiteral606 428) 428
    (rowBound 428) = true := by
  cega

/-- At the node `429π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 429`. -/
theorem row_429 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 429) (cosW 606 trigTableLiteral606 429) 429
    (rowBound 429) = true := by
  cega

/-- At the node `430π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 430`. -/
theorem row_430 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 430) (cosW 606 trigTableLiteral606 430) 430
    (rowBound 430) = true := by
  cega

/-- At the node `431π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 431`. -/
theorem row_431 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 431) (cosW 606 trigTableLiteral606 431) 431
    (rowBound 431) = true := by
  cega

/-- The rows `420 ≤ a < 432` pass their checks. -/
theorem rows_420 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    420 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_420⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_421⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_422⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_423⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_424⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_425⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_426⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_427⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_428⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_429⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_430⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_431⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
