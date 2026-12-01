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
# The rows 96 to 107 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `96π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 96`. -/
theorem evenRow_96 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 96) (cosW 606 trigTableLiteral606 96) 96
    (evenRowBound 96) = true := by
  decide +kernel

/-- At β node `97π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 97`. -/
theorem evenRow_97 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 97) (cosW 606 trigTableLiteral606 97) 97
    (evenRowBound 97) = true := by
  decide +kernel

/-- At β node `98π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 98`. -/
theorem evenRow_98 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 98) (cosW 606 trigTableLiteral606 98) 98
    (evenRowBound 98) = true := by
  decide +kernel

/-- At β node `99π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 99`. -/
theorem evenRow_99 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 99) (cosW 606 trigTableLiteral606 99) 99
    (evenRowBound 99) = true := by
  decide +kernel

/-- At β node `100π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 100`. -/
theorem evenRow_100 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 100) (cosW 606 trigTableLiteral606 100) 100
    (evenRowBound 100) = true := by
  decide +kernel

/-- At β node `101π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 101`. -/
theorem evenRow_101 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 101) (cosW 606 trigTableLiteral606 101) 101
    (evenRowBound 101) = true := by
  decide +kernel

/-- At β node `102π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 102`. -/
theorem evenRow_102 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 102) (cosW 606 trigTableLiteral606 102) 102
    (evenRowBound 102) = true := by
  decide +kernel

/-- At β node `103π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 103`. -/
theorem evenRow_103 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 103) (cosW 606 trigTableLiteral606 103) 103
    (evenRowBound 103) = true := by
  decide +kernel

/-- At β node `104π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 104`. -/
theorem evenRow_104 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 104) (cosW 606 trigTableLiteral606 104) 104
    (evenRowBound 104) = true := by
  decide +kernel

/-- At β node `105π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 105`. -/
theorem evenRow_105 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 105) (cosW 606 trigTableLiteral606 105) 105
    (evenRowBound 105) = true := by
  decide +kernel

/-- At β node `106π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 106`. -/
theorem evenRow_106 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 106) (cosW 606 trigTableLiteral606 106) 106
    (evenRowBound 106) = true := by
  decide +kernel

/-- At β node `107π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 107`. -/
theorem evenRow_107 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 107) (cosW 606 trigTableLiteral606 107) 107
    (evenRowBound 107) = true := by
  decide +kernel

/-- For β rows `96 ≤ a < 108`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_96 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    96 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_96⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_97⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_98⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_99⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_100⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_101⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_102⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_103⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_104⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_105⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_106⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_107⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
