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
# The rows 528 to 539 of the interaction program of the November fields

## Motivation

Do the rows `528 ≤ a < 540` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_528` to `row_539`, `rows_528` (one example, the November data).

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

/-- At the node `528π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 528`. -/
theorem row_528 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 528) (cosW 606 trigTableLiteral606 528) 528
    (rowBound 528) = true := by
  cega

/-- At the node `529π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 529`. -/
theorem row_529 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 529) (cosW 606 trigTableLiteral606 529) 529
    (rowBound 529) = true := by
  cega

/-- At the node `530π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 530`. -/
theorem row_530 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 530) (cosW 606 trigTableLiteral606 530) 530
    (rowBound 530) = true := by
  cega

/-- At the node `531π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 531`. -/
theorem row_531 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 531) (cosW 606 trigTableLiteral606 531) 531
    (rowBound 531) = true := by
  cega

/-- At the node `532π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 532`. -/
theorem row_532 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 532) (cosW 606 trigTableLiteral606 532) 532
    (rowBound 532) = true := by
  cega

/-- At the node `533π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 533`. -/
theorem row_533 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 533) (cosW 606 trigTableLiteral606 533) 533
    (rowBound 533) = true := by
  cega

/-- At the node `534π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 534`. -/
theorem row_534 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 534) (cosW 606 trigTableLiteral606 534) 534
    (rowBound 534) = true := by
  cega

/-- At the node `535π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 535`. -/
theorem row_535 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 535) (cosW 606 trigTableLiteral606 535) 535
    (rowBound 535) = true := by
  cega

/-- At the node `536π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 536`. -/
theorem row_536 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 536) (cosW 606 trigTableLiteral606 536) 536
    (rowBound 536) = true := by
  cega

/-- At the node `537π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 537`. -/
theorem row_537 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 537) (cosW 606 trigTableLiteral606 537) 537
    (rowBound 537) = true := by
  cega

/-- At the node `538π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 538`. -/
theorem row_538 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 538) (cosW 606 trigTableLiteral606 538) 538
    (rowBound 538) = true := by
  cega

/-- At the node `539π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 539`. -/
theorem row_539 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 539) (cosW 606 trigTableLiteral606 539) 539
    (rowBound 539) = true := by
  cega

/-- The rows `528 ≤ a < 540` pass their checks. -/
theorem rows_528 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    528 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_528⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_529⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_530⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_531⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_532⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_533⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_534⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_535⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_536⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_537⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_538⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_539⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
