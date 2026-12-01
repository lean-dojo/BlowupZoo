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
# The rows 120 to 131 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `120π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 120`. -/
theorem evenRow_120 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 120) (cosW 606 trigTableLiteral606 120) 120
    (evenRowBound 120) = true := by
  decide +kernel

/-- At β node `121π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 121`. -/
theorem evenRow_121 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 121) (cosW 606 trigTableLiteral606 121) 121
    (evenRowBound 121) = true := by
  decide +kernel

/-- At β node `122π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 122`. -/
theorem evenRow_122 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 122) (cosW 606 trigTableLiteral606 122) 122
    (evenRowBound 122) = true := by
  decide +kernel

/-- At β node `123π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 123`. -/
theorem evenRow_123 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 123) (cosW 606 trigTableLiteral606 123) 123
    (evenRowBound 123) = true := by
  decide +kernel

/-- At β node `124π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 124`. -/
theorem evenRow_124 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 124) (cosW 606 trigTableLiteral606 124) 124
    (evenRowBound 124) = true := by
  decide +kernel

/-- At β node `125π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 125`. -/
theorem evenRow_125 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 125) (cosW 606 trigTableLiteral606 125) 125
    (evenRowBound 125) = true := by
  decide +kernel

/-- At β node `126π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 126`. -/
theorem evenRow_126 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 126) (cosW 606 trigTableLiteral606 126) 126
    (evenRowBound 126) = true := by
  decide +kernel

/-- At β node `127π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 127`. -/
theorem evenRow_127 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 127) (cosW 606 trigTableLiteral606 127) 127
    (evenRowBound 127) = true := by
  decide +kernel

/-- At β node `128π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 128`. -/
theorem evenRow_128 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 128) (cosW 606 trigTableLiteral606 128) 128
    (evenRowBound 128) = true := by
  decide +kernel

/-- At β node `129π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 129`. -/
theorem evenRow_129 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 129) (cosW 606 trigTableLiteral606 129) 129
    (evenRowBound 129) = true := by
  decide +kernel

/-- At β node `130π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 130`. -/
theorem evenRow_130 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 130) (cosW 606 trigTableLiteral606 130) 130
    (evenRowBound 130) = true := by
  decide +kernel

/-- At β node `131π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 131`. -/
theorem evenRow_131 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 131) (cosW 606 trigTableLiteral606 131) 131
    (evenRowBound 131) = true := by
  decide +kernel

/-- For β rows `120 ≤ a < 132`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_120 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    120 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_120⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_121⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_122⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_123⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_124⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_125⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_126⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_127⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_128⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_129⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_130⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_131⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
