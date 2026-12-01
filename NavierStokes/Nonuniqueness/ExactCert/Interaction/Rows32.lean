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
# The rows 384 to 395 of the interaction program of the November fields

## Motivation

Do the rows `384 ≤ a < 396` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_384` to `row_395`, `rows_384` (one example, the November data).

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

/-- At the node `384π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 384`. -/
theorem row_384 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 384) (cosW 606 trigTableLiteral606 384) 384
    (rowBound 384) = true := by
  cega

/-- At the node `385π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 385`. -/
theorem row_385 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 385) (cosW 606 trigTableLiteral606 385) 385
    (rowBound 385) = true := by
  cega

/-- At the node `386π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 386`. -/
theorem row_386 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 386) (cosW 606 trigTableLiteral606 386) 386
    (rowBound 386) = true := by
  cega

/-- At the node `387π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 387`. -/
theorem row_387 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 387) (cosW 606 trigTableLiteral606 387) 387
    (rowBound 387) = true := by
  cega

/-- At the node `388π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 388`. -/
theorem row_388 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 388) (cosW 606 trigTableLiteral606 388) 388
    (rowBound 388) = true := by
  cega

/-- At the node `389π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 389`. -/
theorem row_389 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 389) (cosW 606 trigTableLiteral606 389) 389
    (rowBound 389) = true := by
  cega

/-- At the node `390π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 390`. -/
theorem row_390 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 390) (cosW 606 trigTableLiteral606 390) 390
    (rowBound 390) = true := by
  cega

/-- At the node `391π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 391`. -/
theorem row_391 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 391) (cosW 606 trigTableLiteral606 391) 391
    (rowBound 391) = true := by
  cega

/-- At the node `392π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 392`. -/
theorem row_392 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 392) (cosW 606 trigTableLiteral606 392) 392
    (rowBound 392) = true := by
  cega

/-- At the node `393π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 393`. -/
theorem row_393 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 393) (cosW 606 trigTableLiteral606 393) 393
    (rowBound 393) = true := by
  cega

/-- At the node `394π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 394`. -/
theorem row_394 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 394) (cosW 606 trigTableLiteral606 394) 394
    (rowBound 394) = true := by
  cega

/-- At the node `395π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 395`. -/
theorem row_395 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 395) (cosW 606 trigTableLiteral606 395) 395
    (rowBound 395) = true := by
  cega

/-- The rows `384 ≤ a < 396` pass their checks. -/
theorem rows_384 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    384 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_384⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_385⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_386⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_387⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_388⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_389⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_390⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_391⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_392⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_393⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_394⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_395⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
