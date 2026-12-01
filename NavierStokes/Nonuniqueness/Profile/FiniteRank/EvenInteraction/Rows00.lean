/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Kernel
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.RowBounds
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The rows 0 to 11 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `0π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 0`. -/
theorem evenRow_0 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 0) (cosW 606 trigTableLiteral606 0) 0
    (evenRowBound 0) = true := by
  decide +kernel

/-- At β node `1π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 1`. -/
theorem evenRow_1 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 1) (cosW 606 trigTableLiteral606 1) 1
    (evenRowBound 1) = true := by
  decide +kernel

/-- At β node `2π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 2`. -/
theorem evenRow_2 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 2) (cosW 606 trigTableLiteral606 2) 2
    (evenRowBound 2) = true := by
  decide +kernel

/-- At β node `3π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 3`. -/
theorem evenRow_3 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 3) (cosW 606 trigTableLiteral606 3) 3
    (evenRowBound 3) = true := by
  decide +kernel

/-- At β node `4π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 4`. -/
theorem evenRow_4 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 4) (cosW 606 trigTableLiteral606 4) 4
    (evenRowBound 4) = true := by
  decide +kernel

/-- At β node `5π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 5`. -/
theorem evenRow_5 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 5) (cosW 606 trigTableLiteral606 5) 5
    (evenRowBound 5) = true := by
  decide +kernel

/-- At β node `6π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 6`. -/
theorem evenRow_6 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 6) (cosW 606 trigTableLiteral606 6) 6
    (evenRowBound 6) = true := by
  decide +kernel

/-- At β node `7π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 7`. -/
theorem evenRow_7 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 7) (cosW 606 trigTableLiteral606 7) 7
    (evenRowBound 7) = true := by
  decide +kernel

/-- At β node `8π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 8`. -/
theorem evenRow_8 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 8) (cosW 606 trigTableLiteral606 8) 8
    (evenRowBound 8) = true := by
  decide +kernel

/-- At β node `9π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 9`. -/
theorem evenRow_9 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 9) (cosW 606 trigTableLiteral606 9) 9
    (evenRowBound 9) = true := by
  decide +kernel

/-- At β node `10π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 10`. -/
theorem evenRow_10 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 10) (cosW 606 trigTableLiteral606 10) 10
    (evenRowBound 10) = true := by
  decide +kernel

/-- At β node `11π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 11`. -/
theorem evenRow_11 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 11) (cosW 606 trigTableLiteral606 11) 11
    (evenRowBound 11) = true := by
  decide +kernel

/-- For β rows `0 ≤ a < 12`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_0 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    0 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_0⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_1⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_2⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_3⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_4⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_5⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_6⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_7⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_8⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_9⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_10⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_11⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
