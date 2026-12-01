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
# The rows 48 to 59 of the interaction program of the November fields

## Motivation

Do the rows `48 ≤ a < 60` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_48` to `row_59`, `rows_48` (one example, the November data).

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

/-- At the node `48π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 48`. -/
theorem row_48 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 48) (cosW 606 trigTableLiteral606 48) 48
    (rowBound 48) = true := by
  cega

/-- At the node `49π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 49`. -/
theorem row_49 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 49) (cosW 606 trigTableLiteral606 49) 49
    (rowBound 49) = true := by
  cega

/-- At the node `50π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 50`. -/
theorem row_50 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 50) (cosW 606 trigTableLiteral606 50) 50
    (rowBound 50) = true := by
  cega

/-- At the node `51π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 51`. -/
theorem row_51 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 51) (cosW 606 trigTableLiteral606 51) 51
    (rowBound 51) = true := by
  cega

/-- At the node `52π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 52`. -/
theorem row_52 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 52) (cosW 606 trigTableLiteral606 52) 52
    (rowBound 52) = true := by
  cega

/-- At the node `53π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 53`. -/
theorem row_53 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 53) (cosW 606 trigTableLiteral606 53) 53
    (rowBound 53) = true := by
  cega

/-- At the node `54π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 54`. -/
theorem row_54 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 54) (cosW 606 trigTableLiteral606 54) 54
    (rowBound 54) = true := by
  cega

/-- At the node `55π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 55`. -/
theorem row_55 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 55) (cosW 606 trigTableLiteral606 55) 55
    (rowBound 55) = true := by
  cega

/-- At the node `56π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 56`. -/
theorem row_56 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 56) (cosW 606 trigTableLiteral606 56) 56
    (rowBound 56) = true := by
  cega

/-- At the node `57π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 57`. -/
theorem row_57 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 57) (cosW 606 trigTableLiteral606 57) 57
    (rowBound 57) = true := by
  cega

/-- At the node `58π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 58`. -/
theorem row_58 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 58) (cosW 606 trigTableLiteral606 58) 58
    (rowBound 58) = true := by
  cega

/-- At the node `59π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 59`. -/
theorem row_59 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 59) (cosW 606 trigTableLiteral606 59) 59
    (rowBound 59) = true := by
  cega

/-- The rows `48 ≤ a < 60` pass their checks. -/
theorem rows_48 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    48 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_48⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_49⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_50⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_51⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_52⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_53⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_54⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_55⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_56⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_57⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_58⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_59⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
