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
# The rows 180 to 191 of the interaction program of the November fields

## Motivation

Do the rows `180 ≤ a < 192` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_180` to `row_191`, `rows_180` (one example, the November data).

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

/-- At the node `180π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 180`. -/
theorem row_180 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 180) (cosW 606 trigTableLiteral606 180) 180
    (rowBound 180) = true := by
  cega

/-- At the node `181π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 181`. -/
theorem row_181 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 181) (cosW 606 trigTableLiteral606 181) 181
    (rowBound 181) = true := by
  cega

/-- At the node `182π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 182`. -/
theorem row_182 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 182) (cosW 606 trigTableLiteral606 182) 182
    (rowBound 182) = true := by
  cega

/-- At the node `183π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 183`. -/
theorem row_183 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 183) (cosW 606 trigTableLiteral606 183) 183
    (rowBound 183) = true := by
  cega

/-- At the node `184π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 184`. -/
theorem row_184 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 184) (cosW 606 trigTableLiteral606 184) 184
    (rowBound 184) = true := by
  cega

/-- At the node `185π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 185`. -/
theorem row_185 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 185) (cosW 606 trigTableLiteral606 185) 185
    (rowBound 185) = true := by
  cega

/-- At the node `186π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 186`. -/
theorem row_186 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 186) (cosW 606 trigTableLiteral606 186) 186
    (rowBound 186) = true := by
  cega

/-- At the node `187π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 187`. -/
theorem row_187 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 187) (cosW 606 trigTableLiteral606 187) 187
    (rowBound 187) = true := by
  cega

/-- At the node `188π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 188`. -/
theorem row_188 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 188) (cosW 606 trigTableLiteral606 188) 188
    (rowBound 188) = true := by
  cega

/-- At the node `189π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 189`. -/
theorem row_189 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 189) (cosW 606 trigTableLiteral606 189) 189
    (rowBound 189) = true := by
  cega

/-- At the node `190π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 190`. -/
theorem row_190 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 190) (cosW 606 trigTableLiteral606 190) 190
    (rowBound 190) = true := by
  cega

/-- At the node `191π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 191`. -/
theorem row_191 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 191) (cosW 606 trigTableLiteral606 191) 191
    (rowBound 191) = true := by
  cega

/-- The rows `180 ≤ a < 192` pass their checks. -/
theorem rows_180 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    180 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_180⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_181⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_182⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_183⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_184⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_185⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_186⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_187⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_188⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_189⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_190⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_191⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
