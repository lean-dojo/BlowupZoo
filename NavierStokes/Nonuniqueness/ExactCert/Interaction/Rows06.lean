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
# The rows 72 to 83 of the interaction program of the November fields

## Motivation

Do the rows `72 ≤ a < 84` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_72` to `row_83`, `rows_72` (one example, the November data).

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

/-- At the node `72π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 72`. -/
theorem row_72 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 72) (cosW 606 trigTableLiteral606 72) 72
    (rowBound 72) = true := by
  cega

/-- At the node `73π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 73`. -/
theorem row_73 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 73) (cosW 606 trigTableLiteral606 73) 73
    (rowBound 73) = true := by
  cega

/-- At the node `74π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 74`. -/
theorem row_74 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 74) (cosW 606 trigTableLiteral606 74) 74
    (rowBound 74) = true := by
  cega

/-- At the node `75π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 75`. -/
theorem row_75 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 75) (cosW 606 trigTableLiteral606 75) 75
    (rowBound 75) = true := by
  cega

/-- At the node `76π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 76`. -/
theorem row_76 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 76) (cosW 606 trigTableLiteral606 76) 76
    (rowBound 76) = true := by
  cega

/-- At the node `77π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 77`. -/
theorem row_77 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 77) (cosW 606 trigTableLiteral606 77) 77
    (rowBound 77) = true := by
  cega

/-- At the node `78π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 78`. -/
theorem row_78 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 78) (cosW 606 trigTableLiteral606 78) 78
    (rowBound 78) = true := by
  cega

/-- At the node `79π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 79`. -/
theorem row_79 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 79) (cosW 606 trigTableLiteral606 79) 79
    (rowBound 79) = true := by
  cega

/-- At the node `80π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 80`. -/
theorem row_80 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 80) (cosW 606 trigTableLiteral606 80) 80
    (rowBound 80) = true := by
  cega

/-- At the node `81π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 81`. -/
theorem row_81 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 81) (cosW 606 trigTableLiteral606 81) 81
    (rowBound 81) = true := by
  cega

/-- At the node `82π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 82`. -/
theorem row_82 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 82) (cosW 606 trigTableLiteral606 82) 82
    (rowBound 82) = true := by
  cega

/-- At the node `83π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 83`. -/
theorem row_83 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 83) (cosW 606 trigTableLiteral606 83) 83
    (rowBound 83) = true := by
  cega

/-- The rows `72 ≤ a < 84` pass their checks. -/
theorem rows_72 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    72 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_72⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_73⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_74⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_75⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_76⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_77⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_78⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_79⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_80⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_81⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_82⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_83⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
