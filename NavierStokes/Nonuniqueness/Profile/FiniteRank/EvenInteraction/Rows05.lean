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
# The rows 60 to 71 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `60π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 60`. -/
theorem evenRow_60 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 60) (cosW 606 trigTableLiteral606 60) 60
    (evenRowBound 60) = true := by
  decide +kernel

/-- At β node `61π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 61`. -/
theorem evenRow_61 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 61) (cosW 606 trigTableLiteral606 61) 61
    (evenRowBound 61) = true := by
  decide +kernel

/-- At β node `62π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 62`. -/
theorem evenRow_62 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 62) (cosW 606 trigTableLiteral606 62) 62
    (evenRowBound 62) = true := by
  decide +kernel

/-- At β node `63π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 63`. -/
theorem evenRow_63 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 63) (cosW 606 trigTableLiteral606 63) 63
    (evenRowBound 63) = true := by
  decide +kernel

/-- At β node `64π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 64`. -/
theorem evenRow_64 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 64) (cosW 606 trigTableLiteral606 64) 64
    (evenRowBound 64) = true := by
  decide +kernel

/-- At β node `65π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 65`. -/
theorem evenRow_65 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 65) (cosW 606 trigTableLiteral606 65) 65
    (evenRowBound 65) = true := by
  decide +kernel

/-- At β node `66π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 66`. -/
theorem evenRow_66 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 66) (cosW 606 trigTableLiteral606 66) 66
    (evenRowBound 66) = true := by
  decide +kernel

/-- At β node `67π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 67`. -/
theorem evenRow_67 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 67) (cosW 606 trigTableLiteral606 67) 67
    (evenRowBound 67) = true := by
  decide +kernel

/-- At β node `68π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 68`. -/
theorem evenRow_68 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 68) (cosW 606 trigTableLiteral606 68) 68
    (evenRowBound 68) = true := by
  decide +kernel

/-- At β node `69π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 69`. -/
theorem evenRow_69 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 69) (cosW 606 trigTableLiteral606 69) 69
    (evenRowBound 69) = true := by
  decide +kernel

/-- At β node `70π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 70`. -/
theorem evenRow_70 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 70) (cosW 606 trigTableLiteral606 70) 70
    (evenRowBound 70) = true := by
  decide +kernel

/-- At β node `71π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 71`. -/
theorem evenRow_71 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 71) (cosW 606 trigTableLiteral606 71) 71
    (evenRowBound 71) = true := by
  decide +kernel

/-- For β rows `60 ≤ a < 72`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_60 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    60 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_60⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_61⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_62⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_63⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_64⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_65⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_66⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_67⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_68⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_69⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_70⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_71⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
