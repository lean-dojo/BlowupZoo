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
# The rows 312 to 323 of the interaction program of the November fields

## Motivation

Do the rows `312 ≤ a < 324` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_312` to `row_323`, `rows_312` (one example, the November data).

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

/-- At the node `312π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 312`. -/
theorem row_312 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 312) (cosW 606 trigTableLiteral606 312) 312
    (rowBound 312) = true := by
  cega

/-- At the node `313π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 313`. -/
theorem row_313 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 313) (cosW 606 trigTableLiteral606 313) 313
    (rowBound 313) = true := by
  cega

/-- At the node `314π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 314`. -/
theorem row_314 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 314) (cosW 606 trigTableLiteral606 314) 314
    (rowBound 314) = true := by
  cega

/-- At the node `315π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 315`. -/
theorem row_315 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 315) (cosW 606 trigTableLiteral606 315) 315
    (rowBound 315) = true := by
  cega

/-- At the node `316π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 316`. -/
theorem row_316 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 316) (cosW 606 trigTableLiteral606 316) 316
    (rowBound 316) = true := by
  cega

/-- At the node `317π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 317`. -/
theorem row_317 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 317) (cosW 606 trigTableLiteral606 317) 317
    (rowBound 317) = true := by
  cega

/-- At the node `318π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 318`. -/
theorem row_318 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 318) (cosW 606 trigTableLiteral606 318) 318
    (rowBound 318) = true := by
  cega

/-- At the node `319π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 319`. -/
theorem row_319 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 319) (cosW 606 trigTableLiteral606 319) 319
    (rowBound 319) = true := by
  cega

/-- At the node `320π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 320`. -/
theorem row_320 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 320) (cosW 606 trigTableLiteral606 320) 320
    (rowBound 320) = true := by
  cega

/-- At the node `321π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 321`. -/
theorem row_321 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 321) (cosW 606 trigTableLiteral606 321) 321
    (rowBound 321) = true := by
  cega

/-- At the node `322π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 322`. -/
theorem row_322 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 322) (cosW 606 trigTableLiteral606 322) 322
    (rowBound 322) = true := by
  cega

/-- At the node `323π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 323`. -/
theorem row_323 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 323) (cosW 606 trigTableLiteral606 323) 323
    (rowBound 323) = true := by
  cega

/-- The rows `312 ≤ a < 324` pass their checks. -/
theorem rows_312 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    312 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_312⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_313⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_314⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_315⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_316⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_317⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_318⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_319⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_320⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_321⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_322⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_323⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
