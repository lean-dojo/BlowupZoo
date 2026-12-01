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
# The rows 84 to 95 of the interaction program of the November fields

## Motivation

Do the rows `84 ≤ a < 96` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_84` to `row_95`, `rows_84` (one example, the November data).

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

/-- At the node `84π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 84`. -/
theorem row_84 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 84) (cosW 606 trigTableLiteral606 84) 84
    (rowBound 84) = true := by
  cega

/-- At the node `85π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 85`. -/
theorem row_85 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 85) (cosW 606 trigTableLiteral606 85) 85
    (rowBound 85) = true := by
  cega

/-- At the node `86π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 86`. -/
theorem row_86 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 86) (cosW 606 trigTableLiteral606 86) 86
    (rowBound 86) = true := by
  cega

/-- At the node `87π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 87`. -/
theorem row_87 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 87) (cosW 606 trigTableLiteral606 87) 87
    (rowBound 87) = true := by
  cega

/-- At the node `88π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 88`. -/
theorem row_88 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 88) (cosW 606 trigTableLiteral606 88) 88
    (rowBound 88) = true := by
  cega

/-- At the node `89π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 89`. -/
theorem row_89 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 89) (cosW 606 trigTableLiteral606 89) 89
    (rowBound 89) = true := by
  cega

/-- At the node `90π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 90`. -/
theorem row_90 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 90) (cosW 606 trigTableLiteral606 90) 90
    (rowBound 90) = true := by
  cega

/-- At the node `91π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 91`. -/
theorem row_91 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 91) (cosW 606 trigTableLiteral606 91) 91
    (rowBound 91) = true := by
  cega

/-- At the node `92π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 92`. -/
theorem row_92 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 92) (cosW 606 trigTableLiteral606 92) 92
    (rowBound 92) = true := by
  cega

/-- At the node `93π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 93`. -/
theorem row_93 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 93) (cosW 606 trigTableLiteral606 93) 93
    (rowBound 93) = true := by
  cega

/-- At the node `94π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 94`. -/
theorem row_94 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 94) (cosW 606 trigTableLiteral606 94) 94
    (rowBound 94) = true := by
  cega

/-- At the node `95π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 95`. -/
theorem row_95 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 95) (cosW 606 trigTableLiteral606 95) 95
    (rowBound 95) = true := by
  cega

/-- The rows `84 ≤ a < 96` pass their checks. -/
theorem rows_84 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    84 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_84⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_85⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_86⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_87⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_88⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_89⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_90⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_91⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_92⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_93⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_94⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_95⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
