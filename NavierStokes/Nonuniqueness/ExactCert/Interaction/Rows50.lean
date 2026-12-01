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
# The rows 600 to 606 of the interaction program of the November fields

## Motivation

Do the rows `600 ≤ a < 607` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_600` to `row_606`, `rows_600` (one example, the November data).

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

/-- At the node `600π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 600`. -/
theorem row_600 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 600) (cosW 606 trigTableLiteral606 600) 600
    (rowBound 600) = true := by
  cega

/-- At the node `601π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 601`. -/
theorem row_601 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 601) (cosW 606 trigTableLiteral606 601) 601
    (rowBound 601) = true := by
  cega

/-- At the node `602π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 602`. -/
theorem row_602 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 602) (cosW 606 trigTableLiteral606 602) 602
    (rowBound 602) = true := by
  cega

/-- At the node `603π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 603`. -/
theorem row_603 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 603) (cosW 606 trigTableLiteral606 603) 603
    (rowBound 603) = true := by
  cega

/-- At the node `604π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 604`. -/
theorem row_604 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 604) (cosW 606 trigTableLiteral606 604) 604
    (rowBound 604) = true := by
  cega

/-- At the node `605π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 605`. -/
theorem row_605 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 605) (cosW 606 trigTableLiteral606 605) 605
    (rowBound 605) = true := by
  cega

/-- At the node `606π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 606`. -/
theorem row_606 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 606) (cosW 606 trigTableLiteral606 606) 606
    (rowBound 606) = true := by
  cega

/-- The rows `600 ≤ a < 607` pass their checks. -/
theorem rows_600 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    600 7 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_600⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_601⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_602⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_603⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_604⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_605⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_606⟩
  | ⟨n + 7, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
