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
# The rows 432 to 443 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `432π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 432`. -/
theorem evenRow_432 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 432) (cosW 606 trigTableLiteral606 432) 432
    (evenRowBound 432) = true := by
  decide +kernel

/-- At β node `433π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 433`. -/
theorem evenRow_433 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 433) (cosW 606 trigTableLiteral606 433) 433
    (evenRowBound 433) = true := by
  decide +kernel

/-- At β node `434π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 434`. -/
theorem evenRow_434 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 434) (cosW 606 trigTableLiteral606 434) 434
    (evenRowBound 434) = true := by
  decide +kernel

/-- At β node `435π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 435`. -/
theorem evenRow_435 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 435) (cosW 606 trigTableLiteral606 435) 435
    (evenRowBound 435) = true := by
  decide +kernel

/-- At β node `436π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 436`. -/
theorem evenRow_436 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 436) (cosW 606 trigTableLiteral606 436) 436
    (evenRowBound 436) = true := by
  decide +kernel

/-- At β node `437π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 437`. -/
theorem evenRow_437 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 437) (cosW 606 trigTableLiteral606 437) 437
    (evenRowBound 437) = true := by
  decide +kernel

/-- At β node `438π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 438`. -/
theorem evenRow_438 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 438) (cosW 606 trigTableLiteral606 438) 438
    (evenRowBound 438) = true := by
  decide +kernel

/-- At β node `439π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 439`. -/
theorem evenRow_439 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 439) (cosW 606 trigTableLiteral606 439) 439
    (evenRowBound 439) = true := by
  decide +kernel

/-- At β node `440π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 440`. -/
theorem evenRow_440 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 440) (cosW 606 trigTableLiteral606 440) 440
    (evenRowBound 440) = true := by
  decide +kernel

/-- At β node `441π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 441`. -/
theorem evenRow_441 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 441) (cosW 606 trigTableLiteral606 441) 441
    (evenRowBound 441) = true := by
  decide +kernel

/-- At β node `442π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 442`. -/
theorem evenRow_442 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 442) (cosW 606 trigTableLiteral606 442) 442
    (evenRowBound 442) = true := by
  decide +kernel

/-- At β node `443π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 443`. -/
theorem evenRow_443 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 443) (cosW 606 trigTableLiteral606 443) 443
    (evenRowBound 443) = true := by
  decide +kernel

/-- For β rows `432 ≤ a < 444`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_432 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    432 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_432⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_433⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_434⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_435⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_436⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_437⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_438⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_439⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_440⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_441⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_442⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_443⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
