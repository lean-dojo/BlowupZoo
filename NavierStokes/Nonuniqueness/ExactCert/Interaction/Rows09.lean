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
# The rows 108 to 119 of the interaction program of the November fields

## Motivation

Do the rows `108 ≤ a < 120` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_108` to `row_119`, `rows_108` (one example, the November data).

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

/-- At the node `108π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 108`. -/
theorem row_108 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 108) (cosW 606 trigTableLiteral606 108) 108
    (rowBound 108) = true := by
  cega

/-- At the node `109π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 109`. -/
theorem row_109 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 109) (cosW 606 trigTableLiteral606 109) 109
    (rowBound 109) = true := by
  cega

/-- At the node `110π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 110`. -/
theorem row_110 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 110) (cosW 606 trigTableLiteral606 110) 110
    (rowBound 110) = true := by
  cega

/-- At the node `111π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 111`. -/
theorem row_111 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 111) (cosW 606 trigTableLiteral606 111) 111
    (rowBound 111) = true := by
  cega

/-- At the node `112π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 112`. -/
theorem row_112 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 112) (cosW 606 trigTableLiteral606 112) 112
    (rowBound 112) = true := by
  cega

/-- At the node `113π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 113`. -/
theorem row_113 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 113) (cosW 606 trigTableLiteral606 113) 113
    (rowBound 113) = true := by
  cega

/-- At the node `114π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 114`. -/
theorem row_114 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 114) (cosW 606 trigTableLiteral606 114) 114
    (rowBound 114) = true := by
  cega

/-- At the node `115π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 115`. -/
theorem row_115 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 115) (cosW 606 trigTableLiteral606 115) 115
    (rowBound 115) = true := by
  cega

/-- At the node `116π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 116`. -/
theorem row_116 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 116) (cosW 606 trigTableLiteral606 116) 116
    (rowBound 116) = true := by
  cega

/-- At the node `117π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 117`. -/
theorem row_117 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 117) (cosW 606 trigTableLiteral606 117) 117
    (rowBound 117) = true := by
  cega

/-- At the node `118π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 118`. -/
theorem row_118 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 118) (cosW 606 trigTableLiteral606 118) 118
    (rowBound 118) = true := by
  cega

/-- At the node `119π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 119`. -/
theorem row_119 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 119) (cosW 606 trigTableLiteral606 119) 119
    (rowBound 119) = true := by
  cega

/-- The rows `108 ≤ a < 120` pass their checks. -/
theorem rows_108 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    108 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_108⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_109⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_110⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_111⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_112⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_113⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_114⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_115⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_116⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_117⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_118⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_119⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
