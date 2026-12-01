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
# The rows 12 to 23 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `12π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 12`. -/
theorem evenRow_12 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 12) (cosW 606 trigTableLiteral606 12) 12
    (evenRowBound 12) = true := by
  decide +kernel

/-- At β node `13π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 13`. -/
theorem evenRow_13 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 13) (cosW 606 trigTableLiteral606 13) 13
    (evenRowBound 13) = true := by
  decide +kernel

/-- At β node `14π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 14`. -/
theorem evenRow_14 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 14) (cosW 606 trigTableLiteral606 14) 14
    (evenRowBound 14) = true := by
  decide +kernel

/-- At β node `15π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 15`. -/
theorem evenRow_15 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 15) (cosW 606 trigTableLiteral606 15) 15
    (evenRowBound 15) = true := by
  decide +kernel

/-- At β node `16π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 16`. -/
theorem evenRow_16 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 16) (cosW 606 trigTableLiteral606 16) 16
    (evenRowBound 16) = true := by
  decide +kernel

/-- At β node `17π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 17`. -/
theorem evenRow_17 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 17) (cosW 606 trigTableLiteral606 17) 17
    (evenRowBound 17) = true := by
  decide +kernel

/-- At β node `18π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 18`. -/
theorem evenRow_18 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 18) (cosW 606 trigTableLiteral606 18) 18
    (evenRowBound 18) = true := by
  decide +kernel

/-- At β node `19π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 19`. -/
theorem evenRow_19 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 19) (cosW 606 trigTableLiteral606 19) 19
    (evenRowBound 19) = true := by
  decide +kernel

/-- At β node `20π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 20`. -/
theorem evenRow_20 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 20) (cosW 606 trigTableLiteral606 20) 20
    (evenRowBound 20) = true := by
  decide +kernel

/-- At β node `21π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 21`. -/
theorem evenRow_21 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 21) (cosW 606 trigTableLiteral606 21) 21
    (evenRowBound 21) = true := by
  decide +kernel

/-- At β node `22π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 22`. -/
theorem evenRow_22 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 22) (cosW 606 trigTableLiteral606 22) 22
    (evenRowBound 22) = true := by
  decide +kernel

/-- At β node `23π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 23`. -/
theorem evenRow_23 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 23) (cosW 606 trigTableLiteral606 23) 23
    (evenRowBound 23) = true := by
  decide +kernel

/-- For β rows `12 ≤ a < 24`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_12 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    12 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_12⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_13⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_14⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_15⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_16⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_17⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_18⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_19⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_20⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_21⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_22⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_23⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
