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
# The rows 492 to 503 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `492π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 492`. -/
theorem evenRow_492 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 492) (cosW 606 trigTableLiteral606 492) 492
    (evenRowBound 492) = true := by
  decide +kernel

/-- At β node `493π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 493`. -/
theorem evenRow_493 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 493) (cosW 606 trigTableLiteral606 493) 493
    (evenRowBound 493) = true := by
  decide +kernel

/-- At β node `494π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 494`. -/
theorem evenRow_494 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 494) (cosW 606 trigTableLiteral606 494) 494
    (evenRowBound 494) = true := by
  decide +kernel

/-- At β node `495π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 495`. -/
theorem evenRow_495 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 495) (cosW 606 trigTableLiteral606 495) 495
    (evenRowBound 495) = true := by
  decide +kernel

/-- At β node `496π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 496`. -/
theorem evenRow_496 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 496) (cosW 606 trigTableLiteral606 496) 496
    (evenRowBound 496) = true := by
  decide +kernel

/-- At β node `497π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 497`. -/
theorem evenRow_497 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 497) (cosW 606 trigTableLiteral606 497) 497
    (evenRowBound 497) = true := by
  decide +kernel

/-- At β node `498π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 498`. -/
theorem evenRow_498 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 498) (cosW 606 trigTableLiteral606 498) 498
    (evenRowBound 498) = true := by
  decide +kernel

/-- At β node `499π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 499`. -/
theorem evenRow_499 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 499) (cosW 606 trigTableLiteral606 499) 499
    (evenRowBound 499) = true := by
  decide +kernel

/-- At β node `500π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 500`. -/
theorem evenRow_500 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 500) (cosW 606 trigTableLiteral606 500) 500
    (evenRowBound 500) = true := by
  decide +kernel

/-- At β node `501π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 501`. -/
theorem evenRow_501 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 501) (cosW 606 trigTableLiteral606 501) 501
    (evenRowBound 501) = true := by
  decide +kernel

/-- At β node `502π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 502`. -/
theorem evenRow_502 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 502) (cosW 606 trigTableLiteral606 502) 502
    (evenRowBound 502) = true := by
  decide +kernel

/-- At β node `503π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 503`. -/
theorem evenRow_503 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 503) (cosW 606 trigTableLiteral606 503) 503
    (evenRowBound 503) = true := by
  decide +kernel

/-- For β rows `492 ≤ a < 504`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_492 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    492 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_492⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_493⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_494⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_495⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_496⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_497⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_498⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_499⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_500⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_501⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_502⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_503⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
