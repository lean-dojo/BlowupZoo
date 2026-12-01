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
# The rows 588 to 599 of the interaction program of the November fields

## Motivation

Do the rows `588 ≤ a < 600` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_588` to `row_599`, `rows_588` (one example, the November data).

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

/-- At the node `588π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 588`. -/
theorem row_588 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 588) (cosW 606 trigTableLiteral606 588) 588
    (rowBound 588) = true := by
  cega

/-- At the node `589π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 589`. -/
theorem row_589 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 589) (cosW 606 trigTableLiteral606 589) 589
    (rowBound 589) = true := by
  cega

/-- At the node `590π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 590`. -/
theorem row_590 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 590) (cosW 606 trigTableLiteral606 590) 590
    (rowBound 590) = true := by
  cega

/-- At the node `591π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 591`. -/
theorem row_591 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 591) (cosW 606 trigTableLiteral606 591) 591
    (rowBound 591) = true := by
  cega

/-- At the node `592π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 592`. -/
theorem row_592 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 592) (cosW 606 trigTableLiteral606 592) 592
    (rowBound 592) = true := by
  cega

/-- At the node `593π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 593`. -/
theorem row_593 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 593) (cosW 606 trigTableLiteral606 593) 593
    (rowBound 593) = true := by
  cega

/-- At the node `594π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 594`. -/
theorem row_594 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 594) (cosW 606 trigTableLiteral606 594) 594
    (rowBound 594) = true := by
  cega

/-- At the node `595π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 595`. -/
theorem row_595 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 595) (cosW 606 trigTableLiteral606 595) 595
    (rowBound 595) = true := by
  cega

/-- At the node `596π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 596`. -/
theorem row_596 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 596) (cosW 606 trigTableLiteral606 596) 596
    (rowBound 596) = true := by
  cega

/-- At the node `597π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 597`. -/
theorem row_597 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 597) (cosW 606 trigTableLiteral606 597) 597
    (rowBound 597) = true := by
  cega

/-- At the node `598π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 598`. -/
theorem row_598 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 598) (cosW 606 trigTableLiteral606 598) 598
    (rowBound 598) = true := by
  cega

/-- At the node `599π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 599`. -/
theorem row_599 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 599) (cosW 606 trigTableLiteral606 599) 599
    (rowBound 599) = true := by
  cega

/-- The rows `588 ≤ a < 600` pass their checks. -/
theorem rows_588 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    588 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_588⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_589⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_590⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_591⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_592⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_593⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_594⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_595⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_596⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_597⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_598⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_599⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
