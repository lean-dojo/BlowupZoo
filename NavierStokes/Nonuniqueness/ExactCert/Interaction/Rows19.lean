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
# The rows 228 to 239 of the interaction program of the November fields

## Motivation

Do the rows `228 ≤ a < 240` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_228` to `row_239`, `rows_228` (one example, the November data).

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

/-- At the node `228π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 228`. -/
theorem row_228 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 228) (cosW 606 trigTableLiteral606 228) 228
    (rowBound 228) = true := by
  cega

/-- At the node `229π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 229`. -/
theorem row_229 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 229) (cosW 606 trigTableLiteral606 229) 229
    (rowBound 229) = true := by
  cega

/-- At the node `230π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 230`. -/
theorem row_230 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 230) (cosW 606 trigTableLiteral606 230) 230
    (rowBound 230) = true := by
  cega

/-- At the node `231π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 231`. -/
theorem row_231 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 231) (cosW 606 trigTableLiteral606 231) 231
    (rowBound 231) = true := by
  cega

/-- At the node `232π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 232`. -/
theorem row_232 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 232) (cosW 606 trigTableLiteral606 232) 232
    (rowBound 232) = true := by
  cega

/-- At the node `233π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 233`. -/
theorem row_233 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 233) (cosW 606 trigTableLiteral606 233) 233
    (rowBound 233) = true := by
  cega

/-- At the node `234π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 234`. -/
theorem row_234 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 234) (cosW 606 trigTableLiteral606 234) 234
    (rowBound 234) = true := by
  cega

/-- At the node `235π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 235`. -/
theorem row_235 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 235) (cosW 606 trigTableLiteral606 235) 235
    (rowBound 235) = true := by
  cega

/-- At the node `236π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 236`. -/
theorem row_236 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 236) (cosW 606 trigTableLiteral606 236) 236
    (rowBound 236) = true := by
  cega

/-- At the node `237π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 237`. -/
theorem row_237 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 237) (cosW 606 trigTableLiteral606 237) 237
    (rowBound 237) = true := by
  cega

/-- At the node `238π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 238`. -/
theorem row_238 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 238) (cosW 606 trigTableLiteral606 238) 238
    (rowBound 238) = true := by
  cega

/-- At the node `239π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 239`. -/
theorem row_239 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 239) (cosW 606 trigTableLiteral606 239) 239
    (rowBound 239) = true := by
  cega

/-- The rows `228 ≤ a < 240` pass their checks. -/
theorem rows_228 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    228 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_228⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_229⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_230⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_231⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_232⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_233⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_234⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_235⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_236⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_237⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_238⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_239⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
