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
# The rows 444 to 455 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `444π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 444`. -/
theorem evenRow_444 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 444) (cosW 606 trigTableLiteral606 444) 444
    (evenRowBound 444) = true := by
  decide +kernel

/-- At β node `445π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 445`. -/
theorem evenRow_445 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 445) (cosW 606 trigTableLiteral606 445) 445
    (evenRowBound 445) = true := by
  decide +kernel

/-- At β node `446π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 446`. -/
theorem evenRow_446 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 446) (cosW 606 trigTableLiteral606 446) 446
    (evenRowBound 446) = true := by
  decide +kernel

/-- At β node `447π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 447`. -/
theorem evenRow_447 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 447) (cosW 606 trigTableLiteral606 447) 447
    (evenRowBound 447) = true := by
  decide +kernel

/-- At β node `448π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 448`. -/
theorem evenRow_448 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 448) (cosW 606 trigTableLiteral606 448) 448
    (evenRowBound 448) = true := by
  decide +kernel

/-- At β node `449π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 449`. -/
theorem evenRow_449 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 449) (cosW 606 trigTableLiteral606 449) 449
    (evenRowBound 449) = true := by
  decide +kernel

/-- At β node `450π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 450`. -/
theorem evenRow_450 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 450) (cosW 606 trigTableLiteral606 450) 450
    (evenRowBound 450) = true := by
  decide +kernel

/-- At β node `451π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 451`. -/
theorem evenRow_451 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 451) (cosW 606 trigTableLiteral606 451) 451
    (evenRowBound 451) = true := by
  decide +kernel

/-- At β node `452π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 452`. -/
theorem evenRow_452 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 452) (cosW 606 trigTableLiteral606 452) 452
    (evenRowBound 452) = true := by
  decide +kernel

/-- At β node `453π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 453`. -/
theorem evenRow_453 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 453) (cosW 606 trigTableLiteral606 453) 453
    (evenRowBound 453) = true := by
  decide +kernel

/-- At β node `454π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 454`. -/
theorem evenRow_454 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 454) (cosW 606 trigTableLiteral606 454) 454
    (evenRowBound 454) = true := by
  decide +kernel

/-- At β node `455π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 455`. -/
theorem evenRow_455 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 455) (cosW 606 trigTableLiteral606 455) 455
    (evenRowBound 455) = true := by
  decide +kernel

/-- For β rows `444 ≤ a < 456`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_444 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    444 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_444⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_445⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_446⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_447⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_448⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_449⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_450⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_451⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_452⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_453⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_454⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_455⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
