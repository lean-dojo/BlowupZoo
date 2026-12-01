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
# The rows 132 to 143 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `132π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 132`. -/
theorem evenRow_132 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 132) (cosW 606 trigTableLiteral606 132) 132
    (evenRowBound 132) = true := by
  decide +kernel

/-- At β node `133π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 133`. -/
theorem evenRow_133 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 133) (cosW 606 trigTableLiteral606 133) 133
    (evenRowBound 133) = true := by
  decide +kernel

/-- At β node `134π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 134`. -/
theorem evenRow_134 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 134) (cosW 606 trigTableLiteral606 134) 134
    (evenRowBound 134) = true := by
  decide +kernel

/-- At β node `135π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 135`. -/
theorem evenRow_135 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 135) (cosW 606 trigTableLiteral606 135) 135
    (evenRowBound 135) = true := by
  decide +kernel

/-- At β node `136π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 136`. -/
theorem evenRow_136 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 136) (cosW 606 trigTableLiteral606 136) 136
    (evenRowBound 136) = true := by
  decide +kernel

/-- At β node `137π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 137`. -/
theorem evenRow_137 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 137) (cosW 606 trigTableLiteral606 137) 137
    (evenRowBound 137) = true := by
  decide +kernel

/-- At β node `138π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 138`. -/
theorem evenRow_138 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 138) (cosW 606 trigTableLiteral606 138) 138
    (evenRowBound 138) = true := by
  decide +kernel

/-- At β node `139π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 139`. -/
theorem evenRow_139 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 139) (cosW 606 trigTableLiteral606 139) 139
    (evenRowBound 139) = true := by
  decide +kernel

/-- At β node `140π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 140`. -/
theorem evenRow_140 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 140) (cosW 606 trigTableLiteral606 140) 140
    (evenRowBound 140) = true := by
  decide +kernel

/-- At β node `141π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 141`. -/
theorem evenRow_141 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 141) (cosW 606 trigTableLiteral606 141) 141
    (evenRowBound 141) = true := by
  decide +kernel

/-- At β node `142π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 142`. -/
theorem evenRow_142 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 142) (cosW 606 trigTableLiteral606 142) 142
    (evenRowBound 142) = true := by
  decide +kernel

/-- At β node `143π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 143`. -/
theorem evenRow_143 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 143) (cosW 606 trigTableLiteral606 143) 143
    (evenRowBound 143) = true := by
  decide +kernel

/-- For β rows `132 ≤ a < 144`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_132 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    132 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_132⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_133⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_134⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_135⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_136⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_137⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_138⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_139⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_140⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_141⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_142⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_143⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
