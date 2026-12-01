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
# The rows 552 to 563 of the interaction program of the November fields

## Motivation

Do the rows `552 ≤ a < 564` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_552` to `row_563`, `rows_552` (one example, the November data).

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

/-- At the node `552π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 552`. -/
theorem row_552 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 552) (cosW 606 trigTableLiteral606 552) 552
    (rowBound 552) = true := by
  cega

/-- At the node `553π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 553`. -/
theorem row_553 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 553) (cosW 606 trigTableLiteral606 553) 553
    (rowBound 553) = true := by
  cega

/-- At the node `554π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 554`. -/
theorem row_554 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 554) (cosW 606 trigTableLiteral606 554) 554
    (rowBound 554) = true := by
  cega

/-- At the node `555π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 555`. -/
theorem row_555 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 555) (cosW 606 trigTableLiteral606 555) 555
    (rowBound 555) = true := by
  cega

/-- At the node `556π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 556`. -/
theorem row_556 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 556) (cosW 606 trigTableLiteral606 556) 556
    (rowBound 556) = true := by
  cega

/-- At the node `557π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 557`. -/
theorem row_557 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 557) (cosW 606 trigTableLiteral606 557) 557
    (rowBound 557) = true := by
  cega

/-- At the node `558π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 558`. -/
theorem row_558 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 558) (cosW 606 trigTableLiteral606 558) 558
    (rowBound 558) = true := by
  cega

/-- At the node `559π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 559`. -/
theorem row_559 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 559) (cosW 606 trigTableLiteral606 559) 559
    (rowBound 559) = true := by
  cega

/-- At the node `560π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 560`. -/
theorem row_560 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 560) (cosW 606 trigTableLiteral606 560) 560
    (rowBound 560) = true := by
  cega

/-- At the node `561π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 561`. -/
theorem row_561 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 561) (cosW 606 trigTableLiteral606 561) 561
    (rowBound 561) = true := by
  cega

/-- At the node `562π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 562`. -/
theorem row_562 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 562) (cosW 606 trigTableLiteral606 562) 562
    (rowBound 562) = true := by
  cega

/-- At the node `563π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 563`. -/
theorem row_563 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 563) (cosW 606 trigTableLiteral606 563) 563
    (rowBound 563) = true := by
  cega

/-- The rows `552 ≤ a < 564` pass their checks. -/
theorem rows_552 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    552 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_552⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_553⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_554⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_555⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_556⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_557⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_558⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_559⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_560⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_561⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_562⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_563⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
