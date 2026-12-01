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
# The rows 192 to 203 of the interaction program of the November fields

## Motivation

Do the rows `192 ≤ a < 204` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_192` to `row_203`, `rows_192` (one example, the November data).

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

/-- At the node `192π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 192`. -/
theorem row_192 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 192) (cosW 606 trigTableLiteral606 192) 192
    (rowBound 192) = true := by
  cega

/-- At the node `193π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 193`. -/
theorem row_193 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 193) (cosW 606 trigTableLiteral606 193) 193
    (rowBound 193) = true := by
  cega

/-- At the node `194π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 194`. -/
theorem row_194 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 194) (cosW 606 trigTableLiteral606 194) 194
    (rowBound 194) = true := by
  cega

/-- At the node `195π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 195`. -/
theorem row_195 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 195) (cosW 606 trigTableLiteral606 195) 195
    (rowBound 195) = true := by
  cega

/-- At the node `196π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 196`. -/
theorem row_196 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 196) (cosW 606 trigTableLiteral606 196) 196
    (rowBound 196) = true := by
  cega

/-- At the node `197π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 197`. -/
theorem row_197 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 197) (cosW 606 trigTableLiteral606 197) 197
    (rowBound 197) = true := by
  cega

/-- At the node `198π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 198`. -/
theorem row_198 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 198) (cosW 606 trigTableLiteral606 198) 198
    (rowBound 198) = true := by
  cega

/-- At the node `199π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 199`. -/
theorem row_199 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 199) (cosW 606 trigTableLiteral606 199) 199
    (rowBound 199) = true := by
  cega

/-- At the node `200π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 200`. -/
theorem row_200 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 200) (cosW 606 trigTableLiteral606 200) 200
    (rowBound 200) = true := by
  cega

/-- At the node `201π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 201`. -/
theorem row_201 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 201) (cosW 606 trigTableLiteral606 201) 201
    (rowBound 201) = true := by
  cega

/-- At the node `202π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 202`. -/
theorem row_202 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 202) (cosW 606 trigTableLiteral606 202) 202
    (rowBound 202) = true := by
  cega

/-- At the node `203π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 203`. -/
theorem row_203 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 203) (cosW 606 trigTableLiteral606 203) 203
    (rowBound 203) = true := by
  cega

/-- The rows `192 ≤ a < 204` pass their checks. -/
theorem rows_192 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    192 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_192⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_193⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_194⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_195⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_196⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_197⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_198⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_199⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_200⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_201⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_202⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_203⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
