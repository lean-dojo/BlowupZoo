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
# The rows 336 to 347 of the interaction program of the November fields

## Motivation

Do the rows `336 ≤ a < 348` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_336` to `row_347`, `rows_336` (one example, the November data).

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

/-- At the node `336π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 336`. -/
theorem row_336 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 336) (cosW 606 trigTableLiteral606 336) 336
    (rowBound 336) = true := by
  cega

/-- At the node `337π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 337`. -/
theorem row_337 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 337) (cosW 606 trigTableLiteral606 337) 337
    (rowBound 337) = true := by
  cega

/-- At the node `338π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 338`. -/
theorem row_338 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 338) (cosW 606 trigTableLiteral606 338) 338
    (rowBound 338) = true := by
  cega

/-- At the node `339π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 339`. -/
theorem row_339 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 339) (cosW 606 trigTableLiteral606 339) 339
    (rowBound 339) = true := by
  cega

/-- At the node `340π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 340`. -/
theorem row_340 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 340) (cosW 606 trigTableLiteral606 340) 340
    (rowBound 340) = true := by
  cega

/-- At the node `341π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 341`. -/
theorem row_341 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 341) (cosW 606 trigTableLiteral606 341) 341
    (rowBound 341) = true := by
  cega

/-- At the node `342π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 342`. -/
theorem row_342 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 342) (cosW 606 trigTableLiteral606 342) 342
    (rowBound 342) = true := by
  cega

/-- At the node `343π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 343`. -/
theorem row_343 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 343) (cosW 606 trigTableLiteral606 343) 343
    (rowBound 343) = true := by
  cega

/-- At the node `344π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 344`. -/
theorem row_344 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 344) (cosW 606 trigTableLiteral606 344) 344
    (rowBound 344) = true := by
  cega

/-- At the node `345π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 345`. -/
theorem row_345 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 345) (cosW 606 trigTableLiteral606 345) 345
    (rowBound 345) = true := by
  cega

/-- At the node `346π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 346`. -/
theorem row_346 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 346) (cosW 606 trigTableLiteral606 346) 346
    (rowBound 346) = true := by
  cega

/-- At the node `347π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 347`. -/
theorem row_347 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 347) (cosW 606 trigTableLiteral606 347) 347
    (rowBound 347) = true := by
  cega

/-- The rows `336 ≤ a < 348` pass their checks. -/
theorem rows_336 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    336 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_336⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_337⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_338⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_339⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_340⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_341⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_342⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_343⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_344⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_345⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_346⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_347⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
