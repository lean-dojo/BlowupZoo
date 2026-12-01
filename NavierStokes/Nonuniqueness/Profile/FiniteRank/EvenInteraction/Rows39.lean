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
# The rows 468 to 479 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `468π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 468`. -/
theorem evenRow_468 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 468) (cosW 606 trigTableLiteral606 468) 468
    (evenRowBound 468) = true := by
  decide +kernel

/-- At β node `469π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 469`. -/
theorem evenRow_469 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 469) (cosW 606 trigTableLiteral606 469) 469
    (evenRowBound 469) = true := by
  decide +kernel

/-- At β node `470π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 470`. -/
theorem evenRow_470 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 470) (cosW 606 trigTableLiteral606 470) 470
    (evenRowBound 470) = true := by
  decide +kernel

/-- At β node `471π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 471`. -/
theorem evenRow_471 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 471) (cosW 606 trigTableLiteral606 471) 471
    (evenRowBound 471) = true := by
  decide +kernel

/-- At β node `472π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 472`. -/
theorem evenRow_472 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 472) (cosW 606 trigTableLiteral606 472) 472
    (evenRowBound 472) = true := by
  decide +kernel

/-- At β node `473π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 473`. -/
theorem evenRow_473 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 473) (cosW 606 trigTableLiteral606 473) 473
    (evenRowBound 473) = true := by
  decide +kernel

/-- At β node `474π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 474`. -/
theorem evenRow_474 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 474) (cosW 606 trigTableLiteral606 474) 474
    (evenRowBound 474) = true := by
  decide +kernel

/-- At β node `475π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 475`. -/
theorem evenRow_475 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 475) (cosW 606 trigTableLiteral606 475) 475
    (evenRowBound 475) = true := by
  decide +kernel

/-- At β node `476π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 476`. -/
theorem evenRow_476 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 476) (cosW 606 trigTableLiteral606 476) 476
    (evenRowBound 476) = true := by
  decide +kernel

/-- At β node `477π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 477`. -/
theorem evenRow_477 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 477) (cosW 606 trigTableLiteral606 477) 477
    (evenRowBound 477) = true := by
  decide +kernel

/-- At β node `478π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 478`. -/
theorem evenRow_478 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 478) (cosW 606 trigTableLiteral606 478) 478
    (evenRowBound 478) = true := by
  decide +kernel

/-- At β node `479π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 479`. -/
theorem evenRow_479 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 479) (cosW 606 trigTableLiteral606 479) 479
    (evenRowBound 479) = true := by
  decide +kernel

/-- For β rows `468 ≤ a < 480`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_468 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    468 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_468⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_469⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_470⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_471⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_472⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_473⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_474⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_475⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_476⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_477⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_478⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_479⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
