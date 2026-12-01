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
# The rows 444 to 455 of the interaction program of the November fields

## Motivation

Do the rows `444 ≤ a < 456` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_444` to `row_455`, `rows_444` (one example, the November data).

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

/-- At the node `444π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 444`. -/
theorem row_444 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 444) (cosW 606 trigTableLiteral606 444) 444
    (rowBound 444) = true := by
  cega

/-- At the node `445π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 445`. -/
theorem row_445 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 445) (cosW 606 trigTableLiteral606 445) 445
    (rowBound 445) = true := by
  cega

/-- At the node `446π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 446`. -/
theorem row_446 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 446) (cosW 606 trigTableLiteral606 446) 446
    (rowBound 446) = true := by
  cega

/-- At the node `447π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 447`. -/
theorem row_447 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 447) (cosW 606 trigTableLiteral606 447) 447
    (rowBound 447) = true := by
  cega

/-- At the node `448π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 448`. -/
theorem row_448 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 448) (cosW 606 trigTableLiteral606 448) 448
    (rowBound 448) = true := by
  cega

/-- At the node `449π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 449`. -/
theorem row_449 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 449) (cosW 606 trigTableLiteral606 449) 449
    (rowBound 449) = true := by
  cega

/-- At the node `450π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 450`. -/
theorem row_450 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 450) (cosW 606 trigTableLiteral606 450) 450
    (rowBound 450) = true := by
  cega

/-- At the node `451π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 451`. -/
theorem row_451 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 451) (cosW 606 trigTableLiteral606 451) 451
    (rowBound 451) = true := by
  cega

/-- At the node `452π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 452`. -/
theorem row_452 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 452) (cosW 606 trigTableLiteral606 452) 452
    (rowBound 452) = true := by
  cega

/-- At the node `453π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 453`. -/
theorem row_453 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 453) (cosW 606 trigTableLiteral606 453) 453
    (rowBound 453) = true := by
  cega

/-- At the node `454π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 454`. -/
theorem row_454 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 454) (cosW 606 trigTableLiteral606 454) 454
    (rowBound 454) = true := by
  cega

/-- At the node `455π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 455`. -/
theorem row_455 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 455) (cosW 606 trigTableLiteral606 455) 455
    (rowBound 455) = true := by
  cega

/-- The rows `444 ≤ a < 456` pass their checks. -/
theorem rows_444 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    444 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_444⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_445⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_446⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_447⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_448⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_449⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_450⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_451⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_452⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_453⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_454⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_455⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
