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
# The rows 576 to 587 of the interaction program of the November fields

## Motivation

Do the rows `576 ≤ a < 588` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_576` to `row_587`, `rows_576` (one example, the November data).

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

/-- At the node `576π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 576`. -/
theorem row_576 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 576) (cosW 606 trigTableLiteral606 576) 576
    (rowBound 576) = true := by
  cega

/-- At the node `577π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 577`. -/
theorem row_577 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 577) (cosW 606 trigTableLiteral606 577) 577
    (rowBound 577) = true := by
  cega

/-- At the node `578π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 578`. -/
theorem row_578 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 578) (cosW 606 trigTableLiteral606 578) 578
    (rowBound 578) = true := by
  cega

/-- At the node `579π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 579`. -/
theorem row_579 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 579) (cosW 606 trigTableLiteral606 579) 579
    (rowBound 579) = true := by
  cega

/-- At the node `580π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 580`. -/
theorem row_580 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 580) (cosW 606 trigTableLiteral606 580) 580
    (rowBound 580) = true := by
  cega

/-- At the node `581π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 581`. -/
theorem row_581 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 581) (cosW 606 trigTableLiteral606 581) 581
    (rowBound 581) = true := by
  cega

/-- At the node `582π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 582`. -/
theorem row_582 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 582) (cosW 606 trigTableLiteral606 582) 582
    (rowBound 582) = true := by
  cega

/-- At the node `583π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 583`. -/
theorem row_583 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 583) (cosW 606 trigTableLiteral606 583) 583
    (rowBound 583) = true := by
  cega

/-- At the node `584π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 584`. -/
theorem row_584 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 584) (cosW 606 trigTableLiteral606 584) 584
    (rowBound 584) = true := by
  cega

/-- At the node `585π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 585`. -/
theorem row_585 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 585) (cosW 606 trigTableLiteral606 585) 585
    (rowBound 585) = true := by
  cega

/-- At the node `586π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 586`. -/
theorem row_586 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 586) (cosW 606 trigTableLiteral606 586) 586
    (rowBound 586) = true := by
  cega

/-- At the node `587π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 587`. -/
theorem row_587 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 587) (cosW 606 trigTableLiteral606 587) 587
    (rowBound 587) = true := by
  cega

/-- The rows `576 ≤ a < 588` pass their checks. -/
theorem rows_576 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    576 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_576⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_577⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_578⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_579⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_580⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_581⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_582⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_583⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_584⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_585⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_586⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_587⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
