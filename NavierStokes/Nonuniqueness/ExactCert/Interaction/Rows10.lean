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
# The rows 120 to 131 of the interaction program of the November fields

## Motivation

Do the rows `120 ≤ a < 132` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_120` to `row_131`, `rows_120` (one example, the November data).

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

/-- At the node `120π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 120`. -/
theorem row_120 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 120) (cosW 606 trigTableLiteral606 120) 120
    (rowBound 120) = true := by
  cega

/-- At the node `121π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 121`. -/
theorem row_121 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 121) (cosW 606 trigTableLiteral606 121) 121
    (rowBound 121) = true := by
  cega

/-- At the node `122π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 122`. -/
theorem row_122 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 122) (cosW 606 trigTableLiteral606 122) 122
    (rowBound 122) = true := by
  cega

/-- At the node `123π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 123`. -/
theorem row_123 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 123) (cosW 606 trigTableLiteral606 123) 123
    (rowBound 123) = true := by
  cega

/-- At the node `124π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 124`. -/
theorem row_124 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 124) (cosW 606 trigTableLiteral606 124) 124
    (rowBound 124) = true := by
  cega

/-- At the node `125π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 125`. -/
theorem row_125 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 125) (cosW 606 trigTableLiteral606 125) 125
    (rowBound 125) = true := by
  cega

/-- At the node `126π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 126`. -/
theorem row_126 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 126) (cosW 606 trigTableLiteral606 126) 126
    (rowBound 126) = true := by
  cega

/-- At the node `127π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 127`. -/
theorem row_127 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 127) (cosW 606 trigTableLiteral606 127) 127
    (rowBound 127) = true := by
  cega

/-- At the node `128π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 128`. -/
theorem row_128 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 128) (cosW 606 trigTableLiteral606 128) 128
    (rowBound 128) = true := by
  cega

/-- At the node `129π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 129`. -/
theorem row_129 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 129) (cosW 606 trigTableLiteral606 129) 129
    (rowBound 129) = true := by
  cega

/-- At the node `130π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 130`. -/
theorem row_130 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 130) (cosW 606 trigTableLiteral606 130) 130
    (rowBound 130) = true := by
  cega

/-- At the node `131π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 131`. -/
theorem row_131 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 131) (cosW 606 trigTableLiteral606 131) 131
    (rowBound 131) = true := by
  cega

/-- The rows `120 ≤ a < 132` pass their checks. -/
theorem rows_120 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    120 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_120⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_121⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_122⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_123⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_124⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_125⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_126⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_127⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_128⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_129⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_130⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_131⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
