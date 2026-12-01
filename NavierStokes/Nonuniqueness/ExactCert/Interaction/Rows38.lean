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
# The rows 456 to 467 of the interaction program of the November fields

## Motivation

Do the rows `456 ≤ a < 468` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_456` to `row_467`, `rows_456` (one example, the November data).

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

/-- At the node `456π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 456`. -/
theorem row_456 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 456) (cosW 606 trigTableLiteral606 456) 456
    (rowBound 456) = true := by
  cega

/-- At the node `457π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 457`. -/
theorem row_457 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 457) (cosW 606 trigTableLiteral606 457) 457
    (rowBound 457) = true := by
  cega

/-- At the node `458π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 458`. -/
theorem row_458 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 458) (cosW 606 trigTableLiteral606 458) 458
    (rowBound 458) = true := by
  cega

/-- At the node `459π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 459`. -/
theorem row_459 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 459) (cosW 606 trigTableLiteral606 459) 459
    (rowBound 459) = true := by
  cega

/-- At the node `460π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 460`. -/
theorem row_460 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 460) (cosW 606 trigTableLiteral606 460) 460
    (rowBound 460) = true := by
  cega

/-- At the node `461π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 461`. -/
theorem row_461 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 461) (cosW 606 trigTableLiteral606 461) 461
    (rowBound 461) = true := by
  cega

/-- At the node `462π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 462`. -/
theorem row_462 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 462) (cosW 606 trigTableLiteral606 462) 462
    (rowBound 462) = true := by
  cega

/-- At the node `463π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 463`. -/
theorem row_463 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 463) (cosW 606 trigTableLiteral606 463) 463
    (rowBound 463) = true := by
  cega

/-- At the node `464π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 464`. -/
theorem row_464 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 464) (cosW 606 trigTableLiteral606 464) 464
    (rowBound 464) = true := by
  cega

/-- At the node `465π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 465`. -/
theorem row_465 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 465) (cosW 606 trigTableLiteral606 465) 465
    (rowBound 465) = true := by
  cega

/-- At the node `466π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 466`. -/
theorem row_466 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 466) (cosW 606 trigTableLiteral606 466) 466
    (rowBound 466) = true := by
  cega

/-- At the node `467π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 467`. -/
theorem row_467 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 467) (cosW 606 trigTableLiteral606 467) 467
    (rowBound 467) = true := by
  cega

/-- The rows `456 ≤ a < 468` pass their checks. -/
theorem rows_456 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    456 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_456⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_457⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_458⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_459⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_460⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_461⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_462⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_463⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_464⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_465⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_466⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_467⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
