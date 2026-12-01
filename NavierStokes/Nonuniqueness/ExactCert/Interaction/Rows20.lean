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
# The rows 240 to 251 of the interaction program of the November fields

## Motivation

Do the rows `240 ≤ a < 252` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_240` to `row_251`, `rows_240` (one example, the November data).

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

/-- At the node `240π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 240`. -/
theorem row_240 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 240) (cosW 606 trigTableLiteral606 240) 240
    (rowBound 240) = true := by
  cega

/-- At the node `241π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 241`. -/
theorem row_241 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 241) (cosW 606 trigTableLiteral606 241) 241
    (rowBound 241) = true := by
  cega

/-- At the node `242π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 242`. -/
theorem row_242 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 242) (cosW 606 trigTableLiteral606 242) 242
    (rowBound 242) = true := by
  cega

/-- At the node `243π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 243`. -/
theorem row_243 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 243) (cosW 606 trigTableLiteral606 243) 243
    (rowBound 243) = true := by
  cega

/-- At the node `244π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 244`. -/
theorem row_244 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 244) (cosW 606 trigTableLiteral606 244) 244
    (rowBound 244) = true := by
  cega

/-- At the node `245π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 245`. -/
theorem row_245 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 245) (cosW 606 trigTableLiteral606 245) 245
    (rowBound 245) = true := by
  cega

/-- At the node `246π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 246`. -/
theorem row_246 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 246) (cosW 606 trigTableLiteral606 246) 246
    (rowBound 246) = true := by
  cega

/-- At the node `247π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 247`. -/
theorem row_247 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 247) (cosW 606 trigTableLiteral606 247) 247
    (rowBound 247) = true := by
  cega

/-- At the node `248π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 248`. -/
theorem row_248 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 248) (cosW 606 trigTableLiteral606 248) 248
    (rowBound 248) = true := by
  cega

/-- At the node `249π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 249`. -/
theorem row_249 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 249) (cosW 606 trigTableLiteral606 249) 249
    (rowBound 249) = true := by
  cega

/-- At the node `250π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 250`. -/
theorem row_250 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 250) (cosW 606 trigTableLiteral606 250) 250
    (rowBound 250) = true := by
  cega

/-- At the node `251π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 251`. -/
theorem row_251 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 251) (cosW 606 trigTableLiteral606 251) 251
    (rowBound 251) = true := by
  cega

/-- The rows `240 ≤ a < 252` pass their checks. -/
theorem rows_240 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    240 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_240⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_241⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_242⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_243⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_244⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_245⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_246⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_247⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_248⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_249⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_250⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_251⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
