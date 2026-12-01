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
# The rows 324 to 335 of the interaction program of the November fields

## Motivation

Do the rows `324 ≤ a < 336` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_324` to `row_335`, `rows_324` (one example, the November data).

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

/-- At the node `324π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 324`. -/
theorem row_324 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 324) (cosW 606 trigTableLiteral606 324) 324
    (rowBound 324) = true := by
  cega

/-- At the node `325π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 325`. -/
theorem row_325 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 325) (cosW 606 trigTableLiteral606 325) 325
    (rowBound 325) = true := by
  cega

/-- At the node `326π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 326`. -/
theorem row_326 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 326) (cosW 606 trigTableLiteral606 326) 326
    (rowBound 326) = true := by
  cega

/-- At the node `327π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 327`. -/
theorem row_327 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 327) (cosW 606 trigTableLiteral606 327) 327
    (rowBound 327) = true := by
  cega

/-- At the node `328π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 328`. -/
theorem row_328 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 328) (cosW 606 trigTableLiteral606 328) 328
    (rowBound 328) = true := by
  cega

/-- At the node `329π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 329`. -/
theorem row_329 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 329) (cosW 606 trigTableLiteral606 329) 329
    (rowBound 329) = true := by
  cega

/-- At the node `330π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 330`. -/
theorem row_330 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 330) (cosW 606 trigTableLiteral606 330) 330
    (rowBound 330) = true := by
  cega

/-- At the node `331π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 331`. -/
theorem row_331 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 331) (cosW 606 trigTableLiteral606 331) 331
    (rowBound 331) = true := by
  cega

/-- At the node `332π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 332`. -/
theorem row_332 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 332) (cosW 606 trigTableLiteral606 332) 332
    (rowBound 332) = true := by
  cega

/-- At the node `333π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 333`. -/
theorem row_333 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 333) (cosW 606 trigTableLiteral606 333) 333
    (rowBound 333) = true := by
  cega

/-- At the node `334π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 334`. -/
theorem row_334 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 334) (cosW 606 trigTableLiteral606 334) 334
    (rowBound 334) = true := by
  cega

/-- At the node `335π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 335`. -/
theorem row_335 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 335) (cosW 606 trigTableLiteral606 335) 335
    (rowBound 335) = true := by
  cega

/-- The rows `324 ≤ a < 336` pass their checks. -/
theorem rows_324 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    324 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_324⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_325⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_326⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_327⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_328⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_329⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_330⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_331⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_332⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_333⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_334⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_335⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
