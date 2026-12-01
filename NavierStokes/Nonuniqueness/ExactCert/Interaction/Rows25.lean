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
# The rows 300 to 311 of the interaction program of the November fields

## Motivation

Do the rows `300 ≤ a < 312` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_300` to `row_311`, `rows_300` (one example, the November data).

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

/-- At the node `300π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 300`. -/
theorem row_300 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 300) (cosW 606 trigTableLiteral606 300) 300
    (rowBound 300) = true := by
  cega

/-- At the node `301π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 301`. -/
theorem row_301 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 301) (cosW 606 trigTableLiteral606 301) 301
    (rowBound 301) = true := by
  cega

/-- At the node `302π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 302`. -/
theorem row_302 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 302) (cosW 606 trigTableLiteral606 302) 302
    (rowBound 302) = true := by
  cega

/-- At the node `303π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 303`. -/
theorem row_303 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 303) (cosW 606 trigTableLiteral606 303) 303
    (rowBound 303) = true := by
  cega

/-- At the node `304π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 304`. -/
theorem row_304 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 304) (cosW 606 trigTableLiteral606 304) 304
    (rowBound 304) = true := by
  cega

/-- At the node `305π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 305`. -/
theorem row_305 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 305) (cosW 606 trigTableLiteral606 305) 305
    (rowBound 305) = true := by
  cega

/-- At the node `306π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 306`. -/
theorem row_306 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 306) (cosW 606 trigTableLiteral606 306) 306
    (rowBound 306) = true := by
  cega

/-- At the node `307π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 307`. -/
theorem row_307 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 307) (cosW 606 trigTableLiteral606 307) 307
    (rowBound 307) = true := by
  cega

/-- At the node `308π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 308`. -/
theorem row_308 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 308) (cosW 606 trigTableLiteral606 308) 308
    (rowBound 308) = true := by
  cega

/-- At the node `309π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 309`. -/
theorem row_309 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 309) (cosW 606 trigTableLiteral606 309) 309
    (rowBound 309) = true := by
  cega

/-- At the node `310π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 310`. -/
theorem row_310 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 310) (cosW 606 trigTableLiteral606 310) 310
    (rowBound 310) = true := by
  cega

/-- At the node `311π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 311`. -/
theorem row_311 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 311) (cosW 606 trigTableLiteral606 311) 311
    (rowBound 311) = true := by
  cega

/-- The rows `300 ≤ a < 312` pass their checks. -/
theorem rows_300 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    300 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_300⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_301⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_302⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_303⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_304⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_305⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_306⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_307⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_308⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_309⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_310⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_311⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
