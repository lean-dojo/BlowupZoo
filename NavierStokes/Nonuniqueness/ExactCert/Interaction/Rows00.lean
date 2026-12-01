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
# The rows 0 to 11 of the interaction program of the November fields

## Motivation

Do the rows `0 ≤ a < 12` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_0` to `row_11`, `rows_0` (one example, the November data).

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

/-- At the node `0π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 0`. -/
theorem row_0 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 0) (cosW 606 trigTableLiteral606 0) 0
    (rowBound 0) = true := by
  cega

/-- At the node `1π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 1`. -/
theorem row_1 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 1) (cosW 606 trigTableLiteral606 1) 1
    (rowBound 1) = true := by
  cega

/-- At the node `2π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 2`. -/
theorem row_2 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 2) (cosW 606 trigTableLiteral606 2) 2
    (rowBound 2) = true := by
  cega

/-- At the node `3π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 3`. -/
theorem row_3 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 3) (cosW 606 trigTableLiteral606 3) 3
    (rowBound 3) = true := by
  cega

/-- At the node `4π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 4`. -/
theorem row_4 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 4) (cosW 606 trigTableLiteral606 4) 4
    (rowBound 4) = true := by
  cega

/-- At the node `5π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 5`. -/
theorem row_5 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 5) (cosW 606 trigTableLiteral606 5) 5
    (rowBound 5) = true := by
  cega

/-- At the node `6π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 6`. -/
theorem row_6 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 6) (cosW 606 trigTableLiteral606 6) 6
    (rowBound 6) = true := by
  cega

/-- At the node `7π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 7`. -/
theorem row_7 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 7) (cosW 606 trigTableLiteral606 7) 7
    (rowBound 7) = true := by
  cega

/-- At the node `8π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 8`. -/
theorem row_8 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 8) (cosW 606 trigTableLiteral606 8) 8
    (rowBound 8) = true := by
  cega

/-- At the node `9π/1212` the first-stage vectors and the cosine parts satisfy their guards, and the
cosine-weighted integer row value is at most `rowBound 9`. -/
theorem row_9 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 9) (cosW 606 trigTableLiteral606 9) 9
    (rowBound 9) = true := by
  cega

/-- At the node `10π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 10`. -/
theorem row_10 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 10) (cosW 606 trigTableLiteral606 10) 10
    (rowBound 10) = true := by
  cega

/-- At the node `11π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 11`. -/
theorem row_11 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 11) (cosW 606 trigTableLiteral606 11) 11
    (rowBound 11) = true := by
  cega

/-- The rows `0 ≤ a < 12` pass their checks. -/
theorem rows_0 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    0 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_0⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_1⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_2⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_3⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_4⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_5⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_6⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_7⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_8⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_9⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_10⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_11⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
