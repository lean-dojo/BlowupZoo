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
# The rows 84 to 95 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `84π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 84`. -/
theorem evenRow_84 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 84) (cosW 606 trigTableLiteral606 84) 84
    (evenRowBound 84) = true := by
  decide +kernel

/-- At β node `85π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 85`. -/
theorem evenRow_85 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 85) (cosW 606 trigTableLiteral606 85) 85
    (evenRowBound 85) = true := by
  decide +kernel

/-- At β node `86π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 86`. -/
theorem evenRow_86 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 86) (cosW 606 trigTableLiteral606 86) 86
    (evenRowBound 86) = true := by
  decide +kernel

/-- At β node `87π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 87`. -/
theorem evenRow_87 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 87) (cosW 606 trigTableLiteral606 87) 87
    (evenRowBound 87) = true := by
  decide +kernel

/-- At β node `88π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 88`. -/
theorem evenRow_88 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 88) (cosW 606 trigTableLiteral606 88) 88
    (evenRowBound 88) = true := by
  decide +kernel

/-- At β node `89π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 89`. -/
theorem evenRow_89 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 89) (cosW 606 trigTableLiteral606 89) 89
    (evenRowBound 89) = true := by
  decide +kernel

/-- At β node `90π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 90`. -/
theorem evenRow_90 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 90) (cosW 606 trigTableLiteral606 90) 90
    (evenRowBound 90) = true := by
  decide +kernel

/-- At β node `91π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 91`. -/
theorem evenRow_91 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 91) (cosW 606 trigTableLiteral606 91) 91
    (evenRowBound 91) = true := by
  decide +kernel

/-- At β node `92π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 92`. -/
theorem evenRow_92 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 92) (cosW 606 trigTableLiteral606 92) 92
    (evenRowBound 92) = true := by
  decide +kernel

/-- At β node `93π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 93`. -/
theorem evenRow_93 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 93) (cosW 606 trigTableLiteral606 93) 93
    (evenRowBound 93) = true := by
  decide +kernel

/-- At β node `94π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 94`. -/
theorem evenRow_94 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 94) (cosW 606 trigTableLiteral606 94) 94
    (evenRowBound 94) = true := by
  decide +kernel

/-- At β node `95π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 95`. -/
theorem evenRow_95 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 95) (cosW 606 trigTableLiteral606 95) 95
    (evenRowBound 95) = true := by
  decide +kernel

/-- For β rows `84 ≤ a < 96`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_84 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    84 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_84⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_85⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_86⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_87⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_88⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_89⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_90⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_91⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_92⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_93⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_94⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_95⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
