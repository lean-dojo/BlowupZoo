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
# The rows 528 to 539 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `528π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 528`. -/
theorem evenRow_528 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 528) (cosW 606 trigTableLiteral606 528) 528
    (evenRowBound 528) = true := by
  decide +kernel

/-- At β node `529π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 529`. -/
theorem evenRow_529 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 529) (cosW 606 trigTableLiteral606 529) 529
    (evenRowBound 529) = true := by
  decide +kernel

/-- At β node `530π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 530`. -/
theorem evenRow_530 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 530) (cosW 606 trigTableLiteral606 530) 530
    (evenRowBound 530) = true := by
  decide +kernel

/-- At β node `531π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 531`. -/
theorem evenRow_531 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 531) (cosW 606 trigTableLiteral606 531) 531
    (evenRowBound 531) = true := by
  decide +kernel

/-- At β node `532π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 532`. -/
theorem evenRow_532 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 532) (cosW 606 trigTableLiteral606 532) 532
    (evenRowBound 532) = true := by
  decide +kernel

/-- At β node `533π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 533`. -/
theorem evenRow_533 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 533) (cosW 606 trigTableLiteral606 533) 533
    (evenRowBound 533) = true := by
  decide +kernel

/-- At β node `534π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 534`. -/
theorem evenRow_534 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 534) (cosW 606 trigTableLiteral606 534) 534
    (evenRowBound 534) = true := by
  decide +kernel

/-- At β node `535π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 535`. -/
theorem evenRow_535 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 535) (cosW 606 trigTableLiteral606 535) 535
    (evenRowBound 535) = true := by
  decide +kernel

/-- At β node `536π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 536`. -/
theorem evenRow_536 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 536) (cosW 606 trigTableLiteral606 536) 536
    (evenRowBound 536) = true := by
  decide +kernel

/-- At β node `537π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 537`. -/
theorem evenRow_537 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 537) (cosW 606 trigTableLiteral606 537) 537
    (evenRowBound 537) = true := by
  decide +kernel

/-- At β node `538π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 538`. -/
theorem evenRow_538 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 538) (cosW 606 trigTableLiteral606 538) 538
    (evenRowBound 538) = true := by
  decide +kernel

/-- At β node `539π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 539`. -/
theorem evenRow_539 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 539) (cosW 606 trigTableLiteral606 539) 539
    (evenRowBound 539) = true := by
  decide +kernel

/-- For β rows `528 ≤ a < 540`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_528 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    528 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_528⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_529⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_530⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_531⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_532⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_533⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_534⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_535⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_536⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_537⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_538⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_539⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
