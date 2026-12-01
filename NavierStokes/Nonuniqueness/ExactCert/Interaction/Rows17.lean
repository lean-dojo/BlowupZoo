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
# The rows 204 to 215 of the interaction program of the November fields

## Motivation

Do the rows `204 ≤ a < 216` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_204` to `row_215`, `rows_204` (one example, the November data).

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

/-- At the node `204π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 204`. -/
theorem row_204 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 204) (cosW 606 trigTableLiteral606 204) 204
    (rowBound 204) = true := by
  cega

/-- At the node `205π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 205`. -/
theorem row_205 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 205) (cosW 606 trigTableLiteral606 205) 205
    (rowBound 205) = true := by
  cega

/-- At the node `206π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 206`. -/
theorem row_206 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 206) (cosW 606 trigTableLiteral606 206) 206
    (rowBound 206) = true := by
  cega

/-- At the node `207π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 207`. -/
theorem row_207 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 207) (cosW 606 trigTableLiteral606 207) 207
    (rowBound 207) = true := by
  cega

/-- At the node `208π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 208`. -/
theorem row_208 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 208) (cosW 606 trigTableLiteral606 208) 208
    (rowBound 208) = true := by
  cega

/-- At the node `209π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 209`. -/
theorem row_209 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 209) (cosW 606 trigTableLiteral606 209) 209
    (rowBound 209) = true := by
  cega

/-- At the node `210π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 210`. -/
theorem row_210 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 210) (cosW 606 trigTableLiteral606 210) 210
    (rowBound 210) = true := by
  cega

/-- At the node `211π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 211`. -/
theorem row_211 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 211) (cosW 606 trigTableLiteral606 211) 211
    (rowBound 211) = true := by
  cega

/-- At the node `212π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 212`. -/
theorem row_212 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 212) (cosW 606 trigTableLiteral606 212) 212
    (rowBound 212) = true := by
  cega

/-- At the node `213π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 213`. -/
theorem row_213 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 213) (cosW 606 trigTableLiteral606 213) 213
    (rowBound 213) = true := by
  cega

/-- At the node `214π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 214`. -/
theorem row_214 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 214) (cosW 606 trigTableLiteral606 214) 214
    (rowBound 214) = true := by
  cega

/-- At the node `215π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 215`. -/
theorem row_215 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 215) (cosW 606 trigTableLiteral606 215) 215
    (rowBound 215) = true := by
  cega

/-- The rows `204 ≤ a < 216` pass their checks. -/
theorem rows_204 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    204 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_204⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_205⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_206⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_207⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_208⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_209⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_210⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_211⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_212⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_213⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_214⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_215⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
