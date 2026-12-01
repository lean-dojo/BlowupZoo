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
# The rows 408 to 419 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `408π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 408`. -/
theorem evenRow_408 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 408) (cosW 606 trigTableLiteral606 408) 408
    (evenRowBound 408) = true := by
  decide +kernel

/-- At β node `409π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 409`. -/
theorem evenRow_409 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 409) (cosW 606 trigTableLiteral606 409) 409
    (evenRowBound 409) = true := by
  decide +kernel

/-- At β node `410π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 410`. -/
theorem evenRow_410 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 410) (cosW 606 trigTableLiteral606 410) 410
    (evenRowBound 410) = true := by
  decide +kernel

/-- At β node `411π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 411`. -/
theorem evenRow_411 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 411) (cosW 606 trigTableLiteral606 411) 411
    (evenRowBound 411) = true := by
  decide +kernel

/-- At β node `412π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 412`. -/
theorem evenRow_412 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 412) (cosW 606 trigTableLiteral606 412) 412
    (evenRowBound 412) = true := by
  decide +kernel

/-- At β node `413π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 413`. -/
theorem evenRow_413 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 413) (cosW 606 trigTableLiteral606 413) 413
    (evenRowBound 413) = true := by
  decide +kernel

/-- At β node `414π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 414`. -/
theorem evenRow_414 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 414) (cosW 606 trigTableLiteral606 414) 414
    (evenRowBound 414) = true := by
  decide +kernel

/-- At β node `415π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 415`. -/
theorem evenRow_415 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 415) (cosW 606 trigTableLiteral606 415) 415
    (evenRowBound 415) = true := by
  decide +kernel

/-- At β node `416π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 416`. -/
theorem evenRow_416 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 416) (cosW 606 trigTableLiteral606 416) 416
    (evenRowBound 416) = true := by
  decide +kernel

/-- At β node `417π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 417`. -/
theorem evenRow_417 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 417) (cosW 606 trigTableLiteral606 417) 417
    (evenRowBound 417) = true := by
  decide +kernel

/-- At β node `418π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 418`. -/
theorem evenRow_418 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 418) (cosW 606 trigTableLiteral606 418) 418
    (evenRowBound 418) = true := by
  decide +kernel

/-- At β node `419π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 419`. -/
theorem evenRow_419 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 419) (cosW 606 trigTableLiteral606 419) 419
    (evenRowBound 419) = true := by
  decide +kernel

/-- For β rows `408 ≤ a < 420`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_408 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    408 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_408⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_409⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_410⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_411⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_412⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_413⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_414⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_415⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_416⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_417⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_418⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_419⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
