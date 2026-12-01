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
# The rows 24 to 35 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `24π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 24`. -/
theorem evenRow_24 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 24) (cosW 606 trigTableLiteral606 24) 24
    (evenRowBound 24) = true := by
  decide +kernel

/-- At β node `25π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 25`. -/
theorem evenRow_25 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 25) (cosW 606 trigTableLiteral606 25) 25
    (evenRowBound 25) = true := by
  decide +kernel

/-- At β node `26π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 26`. -/
theorem evenRow_26 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 26) (cosW 606 trigTableLiteral606 26) 26
    (evenRowBound 26) = true := by
  decide +kernel

/-- At β node `27π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 27`. -/
theorem evenRow_27 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 27) (cosW 606 trigTableLiteral606 27) 27
    (evenRowBound 27) = true := by
  decide +kernel

/-- At β node `28π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 28`. -/
theorem evenRow_28 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 28) (cosW 606 trigTableLiteral606 28) 28
    (evenRowBound 28) = true := by
  decide +kernel

/-- At β node `29π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 29`. -/
theorem evenRow_29 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 29) (cosW 606 trigTableLiteral606 29) 29
    (evenRowBound 29) = true := by
  decide +kernel

/-- At β node `30π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 30`. -/
theorem evenRow_30 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 30) (cosW 606 trigTableLiteral606 30) 30
    (evenRowBound 30) = true := by
  decide +kernel

/-- At β node `31π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 31`. -/
theorem evenRow_31 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 31) (cosW 606 trigTableLiteral606 31) 31
    (evenRowBound 31) = true := by
  decide +kernel

/-- At β node `32π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 32`. -/
theorem evenRow_32 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 32) (cosW 606 trigTableLiteral606 32) 32
    (evenRowBound 32) = true := by
  decide +kernel

/-- At β node `33π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 33`. -/
theorem evenRow_33 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 33) (cosW 606 trigTableLiteral606 33) 33
    (evenRowBound 33) = true := by
  decide +kernel

/-- At β node `34π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 34`. -/
theorem evenRow_34 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 34) (cosW 606 trigTableLiteral606 34) 34
    (evenRowBound 34) = true := by
  decide +kernel

/-- At β node `35π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 35`. -/
theorem evenRow_35 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 35) (cosW 606 trigTableLiteral606 35) 35
    (evenRowBound 35) = true := by
  decide +kernel

/-- For β rows `24 ≤ a < 36`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_24 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    24 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_24⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_25⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_26⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_27⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_28⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_29⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_30⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_31⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_32⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_33⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_34⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_35⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
