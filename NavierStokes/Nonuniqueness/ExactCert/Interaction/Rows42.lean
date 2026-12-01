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
# The rows 504 to 515 of the interaction program of the November fields

## Motivation

Do the rows `504 ≤ a < 516` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_504` to `row_515`, `rows_504` (one example, the November data).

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

/-- At the node `504π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 504`. -/
theorem row_504 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 504) (cosW 606 trigTableLiteral606 504) 504
    (rowBound 504) = true := by
  cega

/-- At the node `505π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 505`. -/
theorem row_505 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 505) (cosW 606 trigTableLiteral606 505) 505
    (rowBound 505) = true := by
  cega

/-- At the node `506π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 506`. -/
theorem row_506 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 506) (cosW 606 trigTableLiteral606 506) 506
    (rowBound 506) = true := by
  cega

/-- At the node `507π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 507`. -/
theorem row_507 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 507) (cosW 606 trigTableLiteral606 507) 507
    (rowBound 507) = true := by
  cega

/-- At the node `508π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 508`. -/
theorem row_508 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 508) (cosW 606 trigTableLiteral606 508) 508
    (rowBound 508) = true := by
  cega

/-- At the node `509π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 509`. -/
theorem row_509 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 509) (cosW 606 trigTableLiteral606 509) 509
    (rowBound 509) = true := by
  cega

/-- At the node `510π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 510`. -/
theorem row_510 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 510) (cosW 606 trigTableLiteral606 510) 510
    (rowBound 510) = true := by
  cega

/-- At the node `511π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 511`. -/
theorem row_511 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 511) (cosW 606 trigTableLiteral606 511) 511
    (rowBound 511) = true := by
  cega

/-- At the node `512π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 512`. -/
theorem row_512 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 512) (cosW 606 trigTableLiteral606 512) 512
    (rowBound 512) = true := by
  cega

/-- At the node `513π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 513`. -/
theorem row_513 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 513) (cosW 606 trigTableLiteral606 513) 513
    (rowBound 513) = true := by
  cega

/-- At the node `514π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 514`. -/
theorem row_514 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 514) (cosW 606 trigTableLiteral606 514) 514
    (rowBound 514) = true := by
  cega

/-- At the node `515π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 515`. -/
theorem row_515 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 515) (cosW 606 trigTableLiteral606 515) 515
    (rowBound 515) = true := by
  cega

/-- The rows `504 ≤ a < 516` pass their checks. -/
theorem rows_504 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    504 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_504⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_505⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_506⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_507⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_508⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_509⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_510⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_511⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_512⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_513⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_514⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_515⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
