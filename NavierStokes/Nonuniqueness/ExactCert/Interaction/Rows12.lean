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
# The rows 144 to 155 of the interaction program of the November fields

## Motivation

Do the rows `144 ≤ a < 156` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_144` to `row_155`, `rows_144` (one example, the November data).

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

/-- At the node `144π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 144`. -/
theorem row_144 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 144) (cosW 606 trigTableLiteral606 144) 144
    (rowBound 144) = true := by
  cega

/-- At the node `145π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 145`. -/
theorem row_145 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 145) (cosW 606 trigTableLiteral606 145) 145
    (rowBound 145) = true := by
  cega

/-- At the node `146π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 146`. -/
theorem row_146 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 146) (cosW 606 trigTableLiteral606 146) 146
    (rowBound 146) = true := by
  cega

/-- At the node `147π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 147`. -/
theorem row_147 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 147) (cosW 606 trigTableLiteral606 147) 147
    (rowBound 147) = true := by
  cega

/-- At the node `148π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 148`. -/
theorem row_148 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 148) (cosW 606 trigTableLiteral606 148) 148
    (rowBound 148) = true := by
  cega

/-- At the node `149π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 149`. -/
theorem row_149 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 149) (cosW 606 trigTableLiteral606 149) 149
    (rowBound 149) = true := by
  cega

/-- At the node `150π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 150`. -/
theorem row_150 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 150) (cosW 606 trigTableLiteral606 150) 150
    (rowBound 150) = true := by
  cega

/-- At the node `151π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 151`. -/
theorem row_151 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 151) (cosW 606 trigTableLiteral606 151) 151
    (rowBound 151) = true := by
  cega

/-- At the node `152π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 152`. -/
theorem row_152 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 152) (cosW 606 trigTableLiteral606 152) 152
    (rowBound 152) = true := by
  cega

/-- At the node `153π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 153`. -/
theorem row_153 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 153) (cosW 606 trigTableLiteral606 153) 153
    (rowBound 153) = true := by
  cega

/-- At the node `154π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 154`. -/
theorem row_154 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 154) (cosW 606 trigTableLiteral606 154) 154
    (rowBound 154) = true := by
  cega

/-- At the node `155π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 155`. -/
theorem row_155 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 155) (cosW 606 trigTableLiteral606 155) 155
    (rowBound 155) = true := by
  cega

/-- The rows `144 ≤ a < 156` pass their checks. -/
theorem rows_144 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    144 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_144⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_145⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_146⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_147⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_148⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_149⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_150⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_151⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_152⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_153⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_154⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_155⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
