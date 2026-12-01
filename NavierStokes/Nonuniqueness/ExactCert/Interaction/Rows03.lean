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
# The rows 36 to 47 of the interaction program of the November fields

## Motivation

Do the rows `36 ≤ a < 48` of the program of (4.85) stay below their bounds?

## The idea

For each node the kernel runs the program on the stored rows of the 18 fields: the first-stage
vectors and the cosine parts stay within their guards, and the integer `cb² V` is at most
`rowBound a`. Each row is one `cega`.

## Main results

* `row_36` to `row_47`, `rows_36` (one example, the November data).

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

/-- At the node `36π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 36`. -/
theorem row_36 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 36) (cosW 606 trigTableLiteral606 36) 36
    (rowBound 36) = true := by
  cega

/-- At the node `37π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 37`. -/
theorem row_37 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 37) (cosW 606 trigTableLiteral606 37) 37
    (rowBound 37) = true := by
  cega

/-- At the node `38π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 38`. -/
theorem row_38 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 38) (cosW 606 trigTableLiteral606 38) 38
    (rowBound 38) = true := by
  cega

/-- At the node `39π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 39`. -/
theorem row_39 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 39) (cosW 606 trigTableLiteral606 39) 39
    (rowBound 39) = true := by
  cega

/-- At the node `40π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 40`. -/
theorem row_40 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 40) (cosW 606 trigTableLiteral606 40) 40
    (rowBound 40) = true := by
  cega

/-- At the node `41π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 41`. -/
theorem row_41 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 41) (cosW 606 trigTableLiteral606 41) 41
    (rowBound 41) = true := by
  cega

/-- At the node `42π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 42`. -/
theorem row_42 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 42) (cosW 606 trigTableLiteral606 42) 42
    (rowBound 42) = true := by
  cega

/-- At the node `43π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 43`. -/
theorem row_43 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 43) (cosW 606 trigTableLiteral606 43) 43
    (rowBound 43) = true := by
  cega

/-- At the node `44π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 44`. -/
theorem row_44 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 44) (cosW 606 trigTableLiteral606 44) 44
    (rowBound 44) = true := by
  cega

/-- At the node `45π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 45`. -/
theorem row_45 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 45) (cosW 606 trigTableLiteral606 45) 45
    (rowBound 45) = true := by
  cega

/-- At the node `46π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 46`. -/
theorem row_46 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 46) (cosW 606 trigTableLiteral606 46) 46
    (rowBound 46) = true := by
  cega

/-- At the node `47π/1212` the first-stage vectors and the cosine parts satisfy their guards, and
the cosine-weighted integer row value is at most `rowBound 47`. -/
theorem row_47 : kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 47) (cosW 606 trigTableLiteral606 47) 47
    (rowBound 47) = true := by
  cega

/-- The rows `36 ≤ a < 48` pass their checks. -/
theorem rows_36 : RangeAll (fun a : Fin 607 ↦ kernel.rowCheck guard stageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true)
    36 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, row_36⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, row_37⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, row_38⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, row_39⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, row_40⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, row_41⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, row_42⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, row_43⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, row_44⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, row_45⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, row_46⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, row_47⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.Exact.Interaction
