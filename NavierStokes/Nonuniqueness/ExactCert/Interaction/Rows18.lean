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
# The rows 216 to 227 of the interaction program of the November fields

## Motivation

Do the rows `216 ≤ a < 228` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_216` to `row_227`, `rows_216` (one example, the November data).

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

/-- At the node `216π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 216`. -/
theorem row_216 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 216) (cosW 606 trigTableLiteral606 216) 216
    (rowBound 216) = true := by
  cega

/-- At the node `217π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 217`. -/
theorem row_217 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 217) (cosW 606 trigTableLiteral606 217) 217
    (rowBound 217) = true := by
  cega

/-- At the node `218π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 218`. -/
theorem row_218 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 218) (cosW 606 trigTableLiteral606 218) 218
    (rowBound 218) = true := by
  cega

/-- At the node `219π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 219`. -/
theorem row_219 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 219) (cosW 606 trigTableLiteral606 219) 219
    (rowBound 219) = true := by
  cega

/-- At the node `220π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 220`. -/
theorem row_220 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 220) (cosW 606 trigTableLiteral606 220) 220
    (rowBound 220) = true := by
  cega

/-- At the node `221π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 221`. -/
theorem row_221 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 221) (cosW 606 trigTableLiteral606 221) 221
    (rowBound 221) = true := by
  cega

/-- At the node `222π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 222`. -/
theorem row_222 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 222) (cosW 606 trigTableLiteral606 222) 222
    (rowBound 222) = true := by
  cega

/-- At the node `223π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 223`. -/
theorem row_223 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 223) (cosW 606 trigTableLiteral606 223) 223
    (rowBound 223) = true := by
  cega

/-- At the node `224π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 224`. -/
theorem row_224 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 224) (cosW 606 trigTableLiteral606 224) 224
    (rowBound 224) = true := by
  cega

/-- At the node `225π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 225`. -/
theorem row_225 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 225) (cosW 606 trigTableLiteral606 225) 225
    (rowBound 225) = true := by
  cega

/-- At the node `226π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 226`. -/
theorem row_226 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 226) (cosW 606 trigTableLiteral606 226) 226
    (rowBound 226) = true := by
  cega

/-- At the node `227π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 227`. -/
theorem row_227 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 227) (cosW 606 trigTableLiteral606 227) 227
    (rowBound 227) = true := by
  cega

/-- The rows `216 ≤ a < 228` pass their checks. -/
theorem rows_216 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    216 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_216⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_217⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_218⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_219⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_220⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_221⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_222⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_223⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_224⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_225⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_226⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_227⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
