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
# The rows 60 to 71 of the interaction program of the November fields

## Motivation

Do the rows `60 ≤ a < 72` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_60` to `row_71`, `rows_60` (one example, the November data).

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

/-- At the node `60π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 60`. -/
theorem row_60 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 60) (cosW 606 trigTableLiteral606 60) 60
    (rowBound 60) = true := by
  cega

/-- At the node `61π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 61`. -/
theorem row_61 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 61) (cosW 606 trigTableLiteral606 61) 61
    (rowBound 61) = true := by
  cega

/-- At the node `62π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 62`. -/
theorem row_62 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 62) (cosW 606 trigTableLiteral606 62) 62
    (rowBound 62) = true := by
  cega

/-- At the node `63π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 63`. -/
theorem row_63 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 63) (cosW 606 trigTableLiteral606 63) 63
    (rowBound 63) = true := by
  cega

/-- At the node `64π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 64`. -/
theorem row_64 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 64) (cosW 606 trigTableLiteral606 64) 64
    (rowBound 64) = true := by
  cega

/-- At the node `65π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 65`. -/
theorem row_65 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 65) (cosW 606 trigTableLiteral606 65) 65
    (rowBound 65) = true := by
  cega

/-- At the node `66π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 66`. -/
theorem row_66 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 66) (cosW 606 trigTableLiteral606 66) 66
    (rowBound 66) = true := by
  cega

/-- At the node `67π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 67`. -/
theorem row_67 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 67) (cosW 606 trigTableLiteral606 67) 67
    (rowBound 67) = true := by
  cega

/-- At the node `68π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 68`. -/
theorem row_68 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 68) (cosW 606 trigTableLiteral606 68) 68
    (rowBound 68) = true := by
  cega

/-- At the node `69π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 69`. -/
theorem row_69 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 69) (cosW 606 trigTableLiteral606 69) 69
    (rowBound 69) = true := by
  cega

/-- At the node `70π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 70`. -/
theorem row_70 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 70) (cosW 606 trigTableLiteral606 70) 70
    (rowBound 70) = true := by
  cega

/-- At the node `71π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 71`. -/
theorem row_71 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 71) (cosW 606 trigTableLiteral606 71) 71
    (rowBound 71) = true := by
  cega

/-- The rows `60 ≤ a < 72` pass their checks. -/
theorem rows_60 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    60 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_60⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_61⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_62⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_63⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_64⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_65⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_66⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_67⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_68⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_69⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_70⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_71⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
