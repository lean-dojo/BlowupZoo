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
# The rows 492 to 503 of the interaction program of the November fields

## Motivation

Do the rows `492 ≤ a < 504` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_492` to `row_503`, `rows_492` (one example, the November data).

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

/-- At the node `492π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 492`. -/
theorem row_492 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 492) (cosW 606 trigTableLiteral606 492) 492
    (rowBound 492) = true := by
  cega

/-- At the node `493π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 493`. -/
theorem row_493 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 493) (cosW 606 trigTableLiteral606 493) 493
    (rowBound 493) = true := by
  cega

/-- At the node `494π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 494`. -/
theorem row_494 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 494) (cosW 606 trigTableLiteral606 494) 494
    (rowBound 494) = true := by
  cega

/-- At the node `495π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 495`. -/
theorem row_495 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 495) (cosW 606 trigTableLiteral606 495) 495
    (rowBound 495) = true := by
  cega

/-- At the node `496π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 496`. -/
theorem row_496 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 496) (cosW 606 trigTableLiteral606 496) 496
    (rowBound 496) = true := by
  cega

/-- At the node `497π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 497`. -/
theorem row_497 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 497) (cosW 606 trigTableLiteral606 497) 497
    (rowBound 497) = true := by
  cega

/-- At the node `498π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 498`. -/
theorem row_498 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 498) (cosW 606 trigTableLiteral606 498) 498
    (rowBound 498) = true := by
  cega

/-- At the node `499π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 499`. -/
theorem row_499 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 499) (cosW 606 trigTableLiteral606 499) 499
    (rowBound 499) = true := by
  cega

/-- At the node `500π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 500`. -/
theorem row_500 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 500) (cosW 606 trigTableLiteral606 500) 500
    (rowBound 500) = true := by
  cega

/-- At the node `501π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 501`. -/
theorem row_501 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 501) (cosW 606 trigTableLiteral606 501) 501
    (rowBound 501) = true := by
  cega

/-- At the node `502π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 502`. -/
theorem row_502 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 502) (cosW 606 trigTableLiteral606 502) 502
    (rowBound 502) = true := by
  cega

/-- At the node `503π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 503`. -/
theorem row_503 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 503) (cosW 606 trigTableLiteral606 503) 503
    (rowBound 503) = true := by
  cega

/-- The rows `492 ≤ a < 504` pass their checks. -/
theorem rows_492 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    492 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_492⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_493⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_494⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_495⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_496⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_497⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_498⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_499⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_500⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_501⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_502⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_503⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
