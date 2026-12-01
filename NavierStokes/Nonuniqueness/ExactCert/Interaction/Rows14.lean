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
# The rows 168 to 179 of the interaction program of the November fields

## Motivation

Do the rows `168 ≤ a < 180` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_168` to `row_179`, `rows_168` (one example, the November data).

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

/-- At the node `168π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 168`. -/
theorem row_168 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 168) (cosW 606 trigTableLiteral606 168) 168
    (rowBound 168) = true := by
  cega

/-- At the node `169π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 169`. -/
theorem row_169 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 169) (cosW 606 trigTableLiteral606 169) 169
    (rowBound 169) = true := by
  cega

/-- At the node `170π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 170`. -/
theorem row_170 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 170) (cosW 606 trigTableLiteral606 170) 170
    (rowBound 170) = true := by
  cega

/-- At the node `171π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 171`. -/
theorem row_171 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 171) (cosW 606 trigTableLiteral606 171) 171
    (rowBound 171) = true := by
  cega

/-- At the node `172π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 172`. -/
theorem row_172 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 172) (cosW 606 trigTableLiteral606 172) 172
    (rowBound 172) = true := by
  cega

/-- At the node `173π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 173`. -/
theorem row_173 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 173) (cosW 606 trigTableLiteral606 173) 173
    (rowBound 173) = true := by
  cega

/-- At the node `174π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 174`. -/
theorem row_174 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 174) (cosW 606 trigTableLiteral606 174) 174
    (rowBound 174) = true := by
  cega

/-- At the node `175π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 175`. -/
theorem row_175 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 175) (cosW 606 trigTableLiteral606 175) 175
    (rowBound 175) = true := by
  cega

/-- At the node `176π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 176`. -/
theorem row_176 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 176) (cosW 606 trigTableLiteral606 176) 176
    (rowBound 176) = true := by
  cega

/-- At the node `177π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 177`. -/
theorem row_177 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 177) (cosW 606 trigTableLiteral606 177) 177
    (rowBound 177) = true := by
  cega

/-- At the node `178π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 178`. -/
theorem row_178 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 178) (cosW 606 trigTableLiteral606 178) 178
    (rowBound 178) = true := by
  cega

/-- At the node `179π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 179`. -/
theorem row_179 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 179) (cosW 606 trigTableLiteral606 179) 179
    (rowBound 179) = true := by
  cega

/-- The rows `168 ≤ a < 180` pass their checks. -/
theorem rows_168 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    168 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_168⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_169⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_170⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_171⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_172⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_173⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_174⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_175⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_176⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_177⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_178⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_179⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
