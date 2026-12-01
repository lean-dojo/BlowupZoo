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
# The rows 540 to 551 of the interaction program of the November fields

## Motivation

Do the rows `540 ≤ a < 552` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_540` to `row_551`, `rows_540` (one example, the November data).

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

/-- At the node `540π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 540`. -/
theorem row_540 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 540) (cosW 606 trigTableLiteral606 540) 540
    (rowBound 540) = true := by
  cega

/-- At the node `541π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 541`. -/
theorem row_541 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 541) (cosW 606 trigTableLiteral606 541) 541
    (rowBound 541) = true := by
  cega

/-- At the node `542π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 542`. -/
theorem row_542 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 542) (cosW 606 trigTableLiteral606 542) 542
    (rowBound 542) = true := by
  cega

/-- At the node `543π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 543`. -/
theorem row_543 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 543) (cosW 606 trigTableLiteral606 543) 543
    (rowBound 543) = true := by
  cega

/-- At the node `544π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 544`. -/
theorem row_544 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 544) (cosW 606 trigTableLiteral606 544) 544
    (rowBound 544) = true := by
  cega

/-- At the node `545π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 545`. -/
theorem row_545 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 545) (cosW 606 trigTableLiteral606 545) 545
    (rowBound 545) = true := by
  cega

/-- At the node `546π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 546`. -/
theorem row_546 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 546) (cosW 606 trigTableLiteral606 546) 546
    (rowBound 546) = true := by
  cega

/-- At the node `547π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 547`. -/
theorem row_547 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 547) (cosW 606 trigTableLiteral606 547) 547
    (rowBound 547) = true := by
  cega

/-- At the node `548π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 548`. -/
theorem row_548 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 548) (cosW 606 trigTableLiteral606 548) 548
    (rowBound 548) = true := by
  cega

/-- At the node `549π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 549`. -/
theorem row_549 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 549) (cosW 606 trigTableLiteral606 549) 549
    (rowBound 549) = true := by
  cega

/-- At the node `550π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 550`. -/
theorem row_550 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 550) (cosW 606 trigTableLiteral606 550) 550
    (rowBound 550) = true := by
  cega

/-- At the node `551π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 551`. -/
theorem row_551 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 551) (cosW 606 trigTableLiteral606 551) 551
    (rowBound 551) = true := by
  cega

/-- The rows `540 ≤ a < 552` pass their checks. -/
theorem rows_540 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    540 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_540⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_541⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_542⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_543⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_544⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_545⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_546⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_547⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_548⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_549⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_550⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_551⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
