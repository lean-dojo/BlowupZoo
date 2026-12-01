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
# The rows 48 to 59 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `48π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 48`. -/
theorem evenRow_48 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 48) (cosW 606 trigTableLiteral606 48) 48
    (evenRowBound 48) = true := by
  decide +kernel

/-- At β node `49π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 49`. -/
theorem evenRow_49 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 49) (cosW 606 trigTableLiteral606 49) 49
    (evenRowBound 49) = true := by
  decide +kernel

/-- At β node `50π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 50`. -/
theorem evenRow_50 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 50) (cosW 606 trigTableLiteral606 50) 50
    (evenRowBound 50) = true := by
  decide +kernel

/-- At β node `51π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 51`. -/
theorem evenRow_51 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 51) (cosW 606 trigTableLiteral606 51) 51
    (evenRowBound 51) = true := by
  decide +kernel

/-- At β node `52π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 52`. -/
theorem evenRow_52 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 52) (cosW 606 trigTableLiteral606 52) 52
    (evenRowBound 52) = true := by
  decide +kernel

/-- At β node `53π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 53`. -/
theorem evenRow_53 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 53) (cosW 606 trigTableLiteral606 53) 53
    (evenRowBound 53) = true := by
  decide +kernel

/-- At β node `54π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 54`. -/
theorem evenRow_54 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 54) (cosW 606 trigTableLiteral606 54) 54
    (evenRowBound 54) = true := by
  decide +kernel

/-- At β node `55π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 55`. -/
theorem evenRow_55 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 55) (cosW 606 trigTableLiteral606 55) 55
    (evenRowBound 55) = true := by
  decide +kernel

/-- At β node `56π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 56`. -/
theorem evenRow_56 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 56) (cosW 606 trigTableLiteral606 56) 56
    (evenRowBound 56) = true := by
  decide +kernel

/-- At β node `57π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 57`. -/
theorem evenRow_57 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 57) (cosW 606 trigTableLiteral606 57) 57
    (evenRowBound 57) = true := by
  decide +kernel

/-- At β node `58π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 58`. -/
theorem evenRow_58 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 58) (cosW 606 trigTableLiteral606 58) 58
    (evenRowBound 58) = true := by
  decide +kernel

/-- At β node `59π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 59`. -/
theorem evenRow_59 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 59) (cosW 606 trigTableLiteral606 59) 59
    (evenRowBound 59) = true := by
  decide +kernel

/-- For β rows `48 ≤ a < 60`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_48 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    48 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_48⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_49⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_50⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_51⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_52⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_53⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_54⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_55⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_56⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_57⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_58⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_59⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
