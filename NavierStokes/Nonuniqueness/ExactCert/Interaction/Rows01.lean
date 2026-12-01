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
# The rows 12 to 23 of the interaction program of the November fields

## Motivation

Do the rows `12 ≤ a < 24` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_12` to `row_23`, `rows_12` (one example, the November data).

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

/-- At the node `12π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 12`. -/
theorem row_12 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 12) (cosW 606 trigTableLiteral606 12) 12
    (rowBound 12) = true := by
  cega

/-- At the node `13π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 13`. -/
theorem row_13 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 13) (cosW 606 trigTableLiteral606 13) 13
    (rowBound 13) = true := by
  cega

/-- At the node `14π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 14`. -/
theorem row_14 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 14) (cosW 606 trigTableLiteral606 14) 14
    (rowBound 14) = true := by
  cega

/-- At the node `15π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 15`. -/
theorem row_15 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 15) (cosW 606 trigTableLiteral606 15) 15
    (rowBound 15) = true := by
  cega

/-- At the node `16π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 16`. -/
theorem row_16 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 16) (cosW 606 trigTableLiteral606 16) 16
    (rowBound 16) = true := by
  cega

/-- At the node `17π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 17`. -/
theorem row_17 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 17) (cosW 606 trigTableLiteral606 17) 17
    (rowBound 17) = true := by
  cega

/-- At the node `18π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 18`. -/
theorem row_18 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 18) (cosW 606 trigTableLiteral606 18) 18
    (rowBound 18) = true := by
  cega

/-- At the node `19π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 19`. -/
theorem row_19 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 19) (cosW 606 trigTableLiteral606 19) 19
    (rowBound 19) = true := by
  cega

/-- At the node `20π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 20`. -/
theorem row_20 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 20) (cosW 606 trigTableLiteral606 20) 20
    (rowBound 20) = true := by
  cega

/-- At the node `21π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 21`. -/
theorem row_21 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 21) (cosW 606 trigTableLiteral606 21) 21
    (rowBound 21) = true := by
  cega

/-- At the node `22π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 22`. -/
theorem row_22 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 22) (cosW 606 trigTableLiteral606 22) 22
    (rowBound 22) = true := by
  cega

/-- At the node `23π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 23`. -/
theorem row_23 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 23) (cosW 606 trigTableLiteral606 23) 23
    (rowBound 23) = true := by
  cega

/-- The rows `12 ≤ a < 24` pass their checks. -/
theorem rows_12 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    12 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_12⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_13⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_14⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_15⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_16⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_17⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_18⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_19⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_20⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_21⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_22⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_23⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
