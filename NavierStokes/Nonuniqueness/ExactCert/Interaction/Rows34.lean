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
# The rows 408 to 419 of the interaction program of the November fields

## Motivation

Do the rows `408 ≤ a < 420` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_408` to `row_419`, `rows_408` (one example, the November data).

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

/-- At the node `408π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 408`. -/
theorem row_408 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 408) (cosW 606 trigTableLiteral606 408) 408
    (rowBound 408) = true := by
  cega

/-- At the node `409π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 409`. -/
theorem row_409 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 409) (cosW 606 trigTableLiteral606 409) 409
    (rowBound 409) = true := by
  cega

/-- At the node `410π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 410`. -/
theorem row_410 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 410) (cosW 606 trigTableLiteral606 410) 410
    (rowBound 410) = true := by
  cega

/-- At the node `411π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 411`. -/
theorem row_411 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 411) (cosW 606 trigTableLiteral606 411) 411
    (rowBound 411) = true := by
  cega

/-- At the node `412π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 412`. -/
theorem row_412 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 412) (cosW 606 trigTableLiteral606 412) 412
    (rowBound 412) = true := by
  cega

/-- At the node `413π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 413`. -/
theorem row_413 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 413) (cosW 606 trigTableLiteral606 413) 413
    (rowBound 413) = true := by
  cega

/-- At the node `414π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 414`. -/
theorem row_414 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 414) (cosW 606 trigTableLiteral606 414) 414
    (rowBound 414) = true := by
  cega

/-- At the node `415π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 415`. -/
theorem row_415 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 415) (cosW 606 trigTableLiteral606 415) 415
    (rowBound 415) = true := by
  cega

/-- At the node `416π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 416`. -/
theorem row_416 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 416) (cosW 606 trigTableLiteral606 416) 416
    (rowBound 416) = true := by
  cega

/-- At the node `417π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 417`. -/
theorem row_417 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 417) (cosW 606 trigTableLiteral606 417) 417
    (rowBound 417) = true := by
  cega

/-- At the node `418π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 418`. -/
theorem row_418 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 418) (cosW 606 trigTableLiteral606 418) 418
    (rowBound 418) = true := by
  cega

/-- At the node `419π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 419`. -/
theorem row_419 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 419) (cosW 606 trigTableLiteral606 419) 419
    (rowBound 419) = true := by
  cega

/-- The rows `408 ≤ a < 420` pass their checks. -/
theorem rows_408 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    408 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_408⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_409⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_410⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_411⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_412⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_413⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_414⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_415⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_416⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_417⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_418⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_419⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
