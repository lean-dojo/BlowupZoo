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
# The rows 276 to 287 of the interaction program of the November fields

## Motivation

Do the rows `276 ≤ a < 288` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_276` to `row_287`, `rows_276` (one example, the November data).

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

/-- At the node `276π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 276`. -/
theorem row_276 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 276) (cosW 606 trigTableLiteral606 276) 276
    (rowBound 276) = true := by
  cega

/-- At the node `277π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 277`. -/
theorem row_277 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 277) (cosW 606 trigTableLiteral606 277) 277
    (rowBound 277) = true := by
  cega

/-- At the node `278π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 278`. -/
theorem row_278 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 278) (cosW 606 trigTableLiteral606 278) 278
    (rowBound 278) = true := by
  cega

/-- At the node `279π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 279`. -/
theorem row_279 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 279) (cosW 606 trigTableLiteral606 279) 279
    (rowBound 279) = true := by
  cega

/-- At the node `280π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 280`. -/
theorem row_280 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 280) (cosW 606 trigTableLiteral606 280) 280
    (rowBound 280) = true := by
  cega

/-- At the node `281π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 281`. -/
theorem row_281 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 281) (cosW 606 trigTableLiteral606 281) 281
    (rowBound 281) = true := by
  cega

/-- At the node `282π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 282`. -/
theorem row_282 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 282) (cosW 606 trigTableLiteral606 282) 282
    (rowBound 282) = true := by
  cega

/-- At the node `283π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 283`. -/
theorem row_283 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 283) (cosW 606 trigTableLiteral606 283) 283
    (rowBound 283) = true := by
  cega

/-- At the node `284π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 284`. -/
theorem row_284 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 284) (cosW 606 trigTableLiteral606 284) 284
    (rowBound 284) = true := by
  cega

/-- At the node `285π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 285`. -/
theorem row_285 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 285) (cosW 606 trigTableLiteral606 285) 285
    (rowBound 285) = true := by
  cega

/-- At the node `286π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 286`. -/
theorem row_286 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 286) (cosW 606 trigTableLiteral606 286) 286
    (rowBound 286) = true := by
  cega

/-- At the node `287π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 287`. -/
theorem row_287 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 287) (cosW 606 trigTableLiteral606 287) 287
    (rowBound 287) = true := by
  cega

/-- The rows `276 ≤ a < 288` pass their checks. -/
theorem rows_276 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    276 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_276⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_277⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_278⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_279⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_280⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_281⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_282⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_283⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_284⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_285⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_286⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_287⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
