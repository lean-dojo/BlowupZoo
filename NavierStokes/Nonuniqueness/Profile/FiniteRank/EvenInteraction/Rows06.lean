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
# The rows 72 to 83 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `72π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 72`. -/
theorem evenRow_72 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 72) (cosW 606 trigTableLiteral606 72) 72
    (evenRowBound 72) = true := by
  decide +kernel

/-- At β node `73π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 73`. -/
theorem evenRow_73 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 73) (cosW 606 trigTableLiteral606 73) 73
    (evenRowBound 73) = true := by
  decide +kernel

/-- At β node `74π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 74`. -/
theorem evenRow_74 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 74) (cosW 606 trigTableLiteral606 74) 74
    (evenRowBound 74) = true := by
  decide +kernel

/-- At β node `75π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 75`. -/
theorem evenRow_75 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 75) (cosW 606 trigTableLiteral606 75) 75
    (evenRowBound 75) = true := by
  decide +kernel

/-- At β node `76π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 76`. -/
theorem evenRow_76 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 76) (cosW 606 trigTableLiteral606 76) 76
    (evenRowBound 76) = true := by
  decide +kernel

/-- At β node `77π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 77`. -/
theorem evenRow_77 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 77) (cosW 606 trigTableLiteral606 77) 77
    (evenRowBound 77) = true := by
  decide +kernel

/-- At β node `78π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 78`. -/
theorem evenRow_78 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 78) (cosW 606 trigTableLiteral606 78) 78
    (evenRowBound 78) = true := by
  decide +kernel

/-- At β node `79π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 79`. -/
theorem evenRow_79 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 79) (cosW 606 trigTableLiteral606 79) 79
    (evenRowBound 79) = true := by
  decide +kernel

/-- At β node `80π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 80`. -/
theorem evenRow_80 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 80) (cosW 606 trigTableLiteral606 80) 80
    (evenRowBound 80) = true := by
  decide +kernel

/-- At β node `81π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 81`. -/
theorem evenRow_81 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 81) (cosW 606 trigTableLiteral606 81) 81
    (evenRowBound 81) = true := by
  decide +kernel

/-- At β node `82π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 82`. -/
theorem evenRow_82 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 82) (cosW 606 trigTableLiteral606 82) 82
    (evenRowBound 82) = true := by
  decide +kernel

/-- At β node `83π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 83`. -/
theorem evenRow_83 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 83) (cosW 606 trigTableLiteral606 83) 83
    (evenRowBound 83) = true := by
  decide +kernel

/-- For β rows `72 ≤ a < 84`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_72 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    72 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_72⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_73⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_74⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_75⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_76⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_77⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_78⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_79⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_80⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_81⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_82⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_83⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
