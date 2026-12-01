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
# The rows 564 to 575 of the interaction program of the November fields

## Motivation

Do the rows `564 ≤ a < 576` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_564` to `row_575`, `rows_564` (one example, the November data).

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

/-- At the node `564π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 564`. -/
theorem row_564 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 564) (cosW 606 trigTableLiteral606 564) 564
    (rowBound 564) = true := by
  cega

/-- At the node `565π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 565`. -/
theorem row_565 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 565) (cosW 606 trigTableLiteral606 565) 565
    (rowBound 565) = true := by
  cega

/-- At the node `566π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 566`. -/
theorem row_566 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 566) (cosW 606 trigTableLiteral606 566) 566
    (rowBound 566) = true := by
  cega

/-- At the node `567π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 567`. -/
theorem row_567 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 567) (cosW 606 trigTableLiteral606 567) 567
    (rowBound 567) = true := by
  cega

/-- At the node `568π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 568`. -/
theorem row_568 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 568) (cosW 606 trigTableLiteral606 568) 568
    (rowBound 568) = true := by
  cega

/-- At the node `569π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 569`. -/
theorem row_569 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 569) (cosW 606 trigTableLiteral606 569) 569
    (rowBound 569) = true := by
  cega

/-- At the node `570π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 570`. -/
theorem row_570 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 570) (cosW 606 trigTableLiteral606 570) 570
    (rowBound 570) = true := by
  cega

/-- At the node `571π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 571`. -/
theorem row_571 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 571) (cosW 606 trigTableLiteral606 571) 571
    (rowBound 571) = true := by
  cega

/-- At the node `572π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 572`. -/
theorem row_572 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 572) (cosW 606 trigTableLiteral606 572) 572
    (rowBound 572) = true := by
  cega

/-- At the node `573π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 573`. -/
theorem row_573 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 573) (cosW 606 trigTableLiteral606 573) 573
    (rowBound 573) = true := by
  cega

/-- At the node `574π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 574`. -/
theorem row_574 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 574) (cosW 606 trigTableLiteral606 574) 574
    (rowBound 574) = true := by
  cega

/-- At the node `575π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 575`. -/
theorem row_575 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 575) (cosW 606 trigTableLiteral606 575) 575
    (rowBound 575) = true := by
  cega

/-- The rows `564 ≤ a < 576` pass their checks. -/
theorem rows_564 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    564 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_564⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_565⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_566⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_567⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_568⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_569⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_570⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_571⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_572⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_573⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_574⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_575⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
