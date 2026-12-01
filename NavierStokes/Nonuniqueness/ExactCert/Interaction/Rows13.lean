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
# The rows 156 to 167 of the interaction program of the November fields

## Motivation

Do the rows `156 ≤ a < 168` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_156` to `row_167`, `rows_156` (one example, the November data).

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

/-- At the node `156π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 156`. -/
theorem row_156 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 156) (cosW 606 trigTableLiteral606 156) 156
    (rowBound 156) = true := by
  cega

/-- At the node `157π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 157`. -/
theorem row_157 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 157) (cosW 606 trigTableLiteral606 157) 157
    (rowBound 157) = true := by
  cega

/-- At the node `158π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 158`. -/
theorem row_158 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 158) (cosW 606 trigTableLiteral606 158) 158
    (rowBound 158) = true := by
  cega

/-- At the node `159π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 159`. -/
theorem row_159 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 159) (cosW 606 trigTableLiteral606 159) 159
    (rowBound 159) = true := by
  cega

/-- At the node `160π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 160`. -/
theorem row_160 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 160) (cosW 606 trigTableLiteral606 160) 160
    (rowBound 160) = true := by
  cega

/-- At the node `161π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 161`. -/
theorem row_161 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 161) (cosW 606 trigTableLiteral606 161) 161
    (rowBound 161) = true := by
  cega

/-- At the node `162π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 162`. -/
theorem row_162 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 162) (cosW 606 trigTableLiteral606 162) 162
    (rowBound 162) = true := by
  cega

/-- At the node `163π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 163`. -/
theorem row_163 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 163) (cosW 606 trigTableLiteral606 163) 163
    (rowBound 163) = true := by
  cega

/-- At the node `164π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 164`. -/
theorem row_164 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 164) (cosW 606 trigTableLiteral606 164) 164
    (rowBound 164) = true := by
  cega

/-- At the node `165π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 165`. -/
theorem row_165 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 165) (cosW 606 trigTableLiteral606 165) 165
    (rowBound 165) = true := by
  cega

/-- At the node `166π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 166`. -/
theorem row_166 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 166) (cosW 606 trigTableLiteral606 166) 166
    (rowBound 166) = true := by
  cega

/-- At the node `167π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 167`. -/
theorem row_167 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 167) (cosW 606 trigTableLiteral606 167) 167
    (rowBound 167) = true := by
  cega

/-- The rows `156 ≤ a < 168` pass their checks. -/
theorem rows_156 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    156 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_156⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_157⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_158⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_159⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_160⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_161⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_162⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_163⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_164⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_165⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_166⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_167⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
