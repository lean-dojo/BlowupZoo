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
# The rows 516 to 527 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `516π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 516`. -/
theorem evenRow_516 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 516) (cosW 606 trigTableLiteral606 516) 516
    (evenRowBound 516) = true := by
  decide +kernel

/-- At β node `517π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 517`. -/
theorem evenRow_517 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 517) (cosW 606 trigTableLiteral606 517) 517
    (evenRowBound 517) = true := by
  decide +kernel

/-- At β node `518π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 518`. -/
theorem evenRow_518 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 518) (cosW 606 trigTableLiteral606 518) 518
    (evenRowBound 518) = true := by
  decide +kernel

/-- At β node `519π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 519`. -/
theorem evenRow_519 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 519) (cosW 606 trigTableLiteral606 519) 519
    (evenRowBound 519) = true := by
  decide +kernel

/-- At β node `520π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 520`. -/
theorem evenRow_520 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 520) (cosW 606 trigTableLiteral606 520) 520
    (evenRowBound 520) = true := by
  decide +kernel

/-- At β node `521π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 521`. -/
theorem evenRow_521 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 521) (cosW 606 trigTableLiteral606 521) 521
    (evenRowBound 521) = true := by
  decide +kernel

/-- At β node `522π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 522`. -/
theorem evenRow_522 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 522) (cosW 606 trigTableLiteral606 522) 522
    (evenRowBound 522) = true := by
  decide +kernel

/-- At β node `523π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 523`. -/
theorem evenRow_523 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 523) (cosW 606 trigTableLiteral606 523) 523
    (evenRowBound 523) = true := by
  decide +kernel

/-- At β node `524π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 524`. -/
theorem evenRow_524 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 524) (cosW 606 trigTableLiteral606 524) 524
    (evenRowBound 524) = true := by
  decide +kernel

/-- At β node `525π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 525`. -/
theorem evenRow_525 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 525) (cosW 606 trigTableLiteral606 525) 525
    (evenRowBound 525) = true := by
  decide +kernel

/-- At β node `526π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 526`. -/
theorem evenRow_526 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 526) (cosW 606 trigTableLiteral606 526) 526
    (evenRowBound 526) = true := by
  decide +kernel

/-- At β node `527π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 527`. -/
theorem evenRow_527 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 527) (cosW 606 trigTableLiteral606 527) 527
    (evenRowBound 527) = true := by
  decide +kernel

/-- For β rows `516 ≤ a < 528`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_516 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    516 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_516⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_517⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_518⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_519⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_520⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_521⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_522⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_523⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_524⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_525⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_526⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_527⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
