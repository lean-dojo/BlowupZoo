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
# The rows 24 to 35 of the interaction program of the November fields

## Motivation

Do the rows `24 ≤ a < 36` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_24` to `row_35`, `rows_24` (one example, the November data).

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

/-- At the node `24π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 24`. -/
theorem row_24 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 24) (cosW 606 trigTableLiteral606 24) 24
    (rowBound 24) = true := by
  cega

/-- At the node `25π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 25`. -/
theorem row_25 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 25) (cosW 606 trigTableLiteral606 25) 25
    (rowBound 25) = true := by
  cega

/-- At the node `26π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 26`. -/
theorem row_26 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 26) (cosW 606 trigTableLiteral606 26) 26
    (rowBound 26) = true := by
  cega

/-- At the node `27π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 27`. -/
theorem row_27 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 27) (cosW 606 trigTableLiteral606 27) 27
    (rowBound 27) = true := by
  cega

/-- At the node `28π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 28`. -/
theorem row_28 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 28) (cosW 606 trigTableLiteral606 28) 28
    (rowBound 28) = true := by
  cega

/-- At the node `29π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 29`. -/
theorem row_29 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 29) (cosW 606 trigTableLiteral606 29) 29
    (rowBound 29) = true := by
  cega

/-- At the node `30π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 30`. -/
theorem row_30 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 30) (cosW 606 trigTableLiteral606 30) 30
    (rowBound 30) = true := by
  cega

/-- At the node `31π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 31`. -/
theorem row_31 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 31) (cosW 606 trigTableLiteral606 31) 31
    (rowBound 31) = true := by
  cega

/-- At the node `32π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 32`. -/
theorem row_32 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 32) (cosW 606 trigTableLiteral606 32) 32
    (rowBound 32) = true := by
  cega

/-- At the node `33π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 33`. -/
theorem row_33 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 33) (cosW 606 trigTableLiteral606 33) 33
    (rowBound 33) = true := by
  cega

/-- At the node `34π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 34`. -/
theorem row_34 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 34) (cosW 606 trigTableLiteral606 34) 34
    (rowBound 34) = true := by
  cega

/-- At the node `35π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 35`. -/
theorem row_35 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 35) (cosW 606 trigTableLiteral606 35) 35
    (rowBound 35) = true := by
  cega

/-- The rows `24 ≤ a < 36` pass their checks. -/
theorem rows_24 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    24 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_24⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_25⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_26⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_27⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_28⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_29⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_30⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_31⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_32⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_33⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_34⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_35⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
