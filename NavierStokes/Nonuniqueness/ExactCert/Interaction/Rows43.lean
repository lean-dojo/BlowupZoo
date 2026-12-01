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
# The rows 516 to 527 of the interaction program of the November fields

## Motivation

Do the rows `516 ≤ a < 528` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_516` to `row_527`, `rows_516` (one example, the November data).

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

/-- At the node `516π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 516`. -/
theorem row_516 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 516) (cosW 606 trigTableLiteral606 516) 516
    (rowBound 516) = true := by
  cega

/-- At the node `517π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 517`. -/
theorem row_517 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 517) (cosW 606 trigTableLiteral606 517) 517
    (rowBound 517) = true := by
  cega

/-- At the node `518π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 518`. -/
theorem row_518 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 518) (cosW 606 trigTableLiteral606 518) 518
    (rowBound 518) = true := by
  cega

/-- At the node `519π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 519`. -/
theorem row_519 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 519) (cosW 606 trigTableLiteral606 519) 519
    (rowBound 519) = true := by
  cega

/-- At the node `520π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 520`. -/
theorem row_520 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 520) (cosW 606 trigTableLiteral606 520) 520
    (rowBound 520) = true := by
  cega

/-- At the node `521π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 521`. -/
theorem row_521 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 521) (cosW 606 trigTableLiteral606 521) 521
    (rowBound 521) = true := by
  cega

/-- At the node `522π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 522`. -/
theorem row_522 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 522) (cosW 606 trigTableLiteral606 522) 522
    (rowBound 522) = true := by
  cega

/-- At the node `523π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 523`. -/
theorem row_523 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 523) (cosW 606 trigTableLiteral606 523) 523
    (rowBound 523) = true := by
  cega

/-- At the node `524π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 524`. -/
theorem row_524 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 524) (cosW 606 trigTableLiteral606 524) 524
    (rowBound 524) = true := by
  cega

/-- At the node `525π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 525`. -/
theorem row_525 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 525) (cosW 606 trigTableLiteral606 525) 525
    (rowBound 525) = true := by
  cega

/-- At the node `526π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 526`. -/
theorem row_526 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 526) (cosW 606 trigTableLiteral606 526) 526
    (rowBound 526) = true := by
  cega

/-- At the node `527π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 527`. -/
theorem row_527 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 527) (cosW 606 trigTableLiteral606 527) 527
    (rowBound 527) = true := by
  cega

/-- The rows `516 ≤ a < 528` pass their checks. -/
theorem rows_516 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    516 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_516⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_517⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_518⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_519⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_520⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_521⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_522⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_523⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_524⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_525⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_526⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_527⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
