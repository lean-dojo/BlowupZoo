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
# The rows 396 to 407 of the interaction program of the November fields

## Motivation

Do the rows `396 ≤ a < 408` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_396` to `row_407`, `rows_396` (one example, the November data).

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

/-- At the node `396π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 396`. -/
theorem row_396 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 396) (cosW 606 trigTableLiteral606 396) 396
    (rowBound 396) = true := by
  cega

/-- At the node `397π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 397`. -/
theorem row_397 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 397) (cosW 606 trigTableLiteral606 397) 397
    (rowBound 397) = true := by
  cega

/-- At the node `398π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 398`. -/
theorem row_398 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 398) (cosW 606 trigTableLiteral606 398) 398
    (rowBound 398) = true := by
  cega

/-- At the node `399π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 399`. -/
theorem row_399 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 399) (cosW 606 trigTableLiteral606 399) 399
    (rowBound 399) = true := by
  cega

/-- At the node `400π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 400`. -/
theorem row_400 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 400) (cosW 606 trigTableLiteral606 400) 400
    (rowBound 400) = true := by
  cega

/-- At the node `401π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 401`. -/
theorem row_401 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 401) (cosW 606 trigTableLiteral606 401) 401
    (rowBound 401) = true := by
  cega

/-- At the node `402π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 402`. -/
theorem row_402 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 402) (cosW 606 trigTableLiteral606 402) 402
    (rowBound 402) = true := by
  cega

/-- At the node `403π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 403`. -/
theorem row_403 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 403) (cosW 606 trigTableLiteral606 403) 403
    (rowBound 403) = true := by
  cega

/-- At the node `404π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 404`. -/
theorem row_404 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 404) (cosW 606 trigTableLiteral606 404) 404
    (rowBound 404) = true := by
  cega

/-- At the node `405π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 405`. -/
theorem row_405 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 405) (cosW 606 trigTableLiteral606 405) 405
    (rowBound 405) = true := by
  cega

/-- At the node `406π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 406`. -/
theorem row_406 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 406) (cosW 606 trigTableLiteral606 406) 406
    (rowBound 406) = true := by
  cega

/-- At the node `407π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 407`. -/
theorem row_407 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 407) (cosW 606 trigTableLiteral606 407) 407
    (rowBound 407) = true := by
  cega

/-- The rows `396 ≤ a < 408` pass their checks. -/
theorem rows_396 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    396 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_396⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_397⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_398⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_399⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_400⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_401⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_402⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_403⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_404⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_405⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_406⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_407⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
