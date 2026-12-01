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
# The rows 480 to 491 of the interaction program of the November fields

## Motivation

Do the rows `480 ≤ a < 492` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_480` to `row_491`, `rows_480` (one example, the November data).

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

/-- At the node `480π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 480`. -/
theorem row_480 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 480) (cosW 606 trigTableLiteral606 480) 480
    (rowBound 480) = true := by
  cega

/-- At the node `481π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 481`. -/
theorem row_481 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 481) (cosW 606 trigTableLiteral606 481) 481
    (rowBound 481) = true := by
  cega

/-- At the node `482π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 482`. -/
theorem row_482 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 482) (cosW 606 trigTableLiteral606 482) 482
    (rowBound 482) = true := by
  cega

/-- At the node `483π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 483`. -/
theorem row_483 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 483) (cosW 606 trigTableLiteral606 483) 483
    (rowBound 483) = true := by
  cega

/-- At the node `484π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 484`. -/
theorem row_484 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 484) (cosW 606 trigTableLiteral606 484) 484
    (rowBound 484) = true := by
  cega

/-- At the node `485π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 485`. -/
theorem row_485 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 485) (cosW 606 trigTableLiteral606 485) 485
    (rowBound 485) = true := by
  cega

/-- At the node `486π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 486`. -/
theorem row_486 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 486) (cosW 606 trigTableLiteral606 486) 486
    (rowBound 486) = true := by
  cega

/-- At the node `487π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 487`. -/
theorem row_487 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 487) (cosW 606 trigTableLiteral606 487) 487
    (rowBound 487) = true := by
  cega

/-- At the node `488π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 488`. -/
theorem row_488 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 488) (cosW 606 trigTableLiteral606 488) 488
    (rowBound 488) = true := by
  cega

/-- At the node `489π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 489`. -/
theorem row_489 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 489) (cosW 606 trigTableLiteral606 489) 489
    (rowBound 489) = true := by
  cega

/-- At the node `490π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 490`. -/
theorem row_490 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 490) (cosW 606 trigTableLiteral606 490) 490
    (rowBound 490) = true := by
  cega

/-- At the node `491π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 491`. -/
theorem row_491 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 491) (cosW 606 trigTableLiteral606 491) 491
    (rowBound 491) = true := by
  cega

/-- The rows `480 ≤ a < 492` pass their checks. -/
theorem rows_480 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    480 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_480⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_481⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_482⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_483⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_484⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_485⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_486⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_487⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_488⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_489⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_490⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_491⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
