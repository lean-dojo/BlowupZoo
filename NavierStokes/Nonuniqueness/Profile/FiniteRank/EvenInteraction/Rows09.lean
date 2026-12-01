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
# The rows 108 to 119 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `108π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 108`. -/
theorem evenRow_108 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 108) (cosW 606 trigTableLiteral606 108) 108
    (evenRowBound 108) = true := by
  decide +kernel

/-- At β node `109π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 109`. -/
theorem evenRow_109 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 109) (cosW 606 trigTableLiteral606 109) 109
    (evenRowBound 109) = true := by
  decide +kernel

/-- At β node `110π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 110`. -/
theorem evenRow_110 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 110) (cosW 606 trigTableLiteral606 110) 110
    (evenRowBound 110) = true := by
  decide +kernel

/-- At β node `111π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 111`. -/
theorem evenRow_111 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 111) (cosW 606 trigTableLiteral606 111) 111
    (evenRowBound 111) = true := by
  decide +kernel

/-- At β node `112π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 112`. -/
theorem evenRow_112 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 112) (cosW 606 trigTableLiteral606 112) 112
    (evenRowBound 112) = true := by
  decide +kernel

/-- At β node `113π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 113`. -/
theorem evenRow_113 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 113) (cosW 606 trigTableLiteral606 113) 113
    (evenRowBound 113) = true := by
  decide +kernel

/-- At β node `114π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 114`. -/
theorem evenRow_114 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 114) (cosW 606 trigTableLiteral606 114) 114
    (evenRowBound 114) = true := by
  decide +kernel

/-- At β node `115π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 115`. -/
theorem evenRow_115 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 115) (cosW 606 trigTableLiteral606 115) 115
    (evenRowBound 115) = true := by
  decide +kernel

/-- At β node `116π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 116`. -/
theorem evenRow_116 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 116) (cosW 606 trigTableLiteral606 116) 116
    (evenRowBound 116) = true := by
  decide +kernel

/-- At β node `117π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 117`. -/
theorem evenRow_117 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 117) (cosW 606 trigTableLiteral606 117) 117
    (evenRowBound 117) = true := by
  decide +kernel

/-- At β node `118π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 118`. -/
theorem evenRow_118 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 118) (cosW 606 trigTableLiteral606 118) 118
    (evenRowBound 118) = true := by
  decide +kernel

/-- At β node `119π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 119`. -/
theorem evenRow_119 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 119) (cosW 606 trigTableLiteral606 119) 119
    (evenRowBound 119) = true := by
  decide +kernel

/-- For β rows `108 ≤ a < 120`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_108 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    108 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_108⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_109⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_110⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_111⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_112⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_113⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_114⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_115⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_116⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_117⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_118⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_119⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
