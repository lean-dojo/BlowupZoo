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
# The rows 36 to 47 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `36π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 36`. -/
theorem evenRow_36 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 36) (cosW 606 trigTableLiteral606 36) 36
    (evenRowBound 36) = true := by
  decide +kernel

/-- At β node `37π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 37`. -/
theorem evenRow_37 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 37) (cosW 606 trigTableLiteral606 37) 37
    (evenRowBound 37) = true := by
  decide +kernel

/-- At β node `38π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 38`. -/
theorem evenRow_38 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 38) (cosW 606 trigTableLiteral606 38) 38
    (evenRowBound 38) = true := by
  decide +kernel

/-- At β node `39π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 39`. -/
theorem evenRow_39 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 39) (cosW 606 trigTableLiteral606 39) 39
    (evenRowBound 39) = true := by
  decide +kernel

/-- At β node `40π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 40`. -/
theorem evenRow_40 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 40) (cosW 606 trigTableLiteral606 40) 40
    (evenRowBound 40) = true := by
  decide +kernel

/-- At β node `41π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 41`. -/
theorem evenRow_41 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 41) (cosW 606 trigTableLiteral606 41) 41
    (evenRowBound 41) = true := by
  decide +kernel

/-- At β node `42π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 42`. -/
theorem evenRow_42 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 42) (cosW 606 trigTableLiteral606 42) 42
    (evenRowBound 42) = true := by
  decide +kernel

/-- At β node `43π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 43`. -/
theorem evenRow_43 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 43) (cosW 606 trigTableLiteral606 43) 43
    (evenRowBound 43) = true := by
  decide +kernel

/-- At β node `44π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 44`. -/
theorem evenRow_44 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 44) (cosW 606 trigTableLiteral606 44) 44
    (evenRowBound 44) = true := by
  decide +kernel

/-- At β node `45π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 45`. -/
theorem evenRow_45 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 45) (cosW 606 trigTableLiteral606 45) 45
    (evenRowBound 45) = true := by
  decide +kernel

/-- At β node `46π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 46`. -/
theorem evenRow_46 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 46) (cosW 606 trigTableLiteral606 46) 46
    (evenRowBound 46) = true := by
  decide +kernel

/-- At β node `47π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 47`. -/
theorem evenRow_47 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 47) (cosW 606 trigTableLiteral606 47) 47
    (evenRowBound 47) = true := by
  decide +kernel

/-- For β rows `36 ≤ a < 48`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_36 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    36 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_36⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_37⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_38⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_39⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_40⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_41⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_42⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_43⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_44⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_45⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_46⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_47⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
