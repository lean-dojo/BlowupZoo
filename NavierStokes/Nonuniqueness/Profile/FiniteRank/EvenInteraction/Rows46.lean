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
# The rows 552 to 563 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `552π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 552`. -/
theorem evenRow_552 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 552) (cosW 606 trigTableLiteral606 552) 552
    (evenRowBound 552) = true := by
  decide +kernel

/-- At β node `553π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 553`. -/
theorem evenRow_553 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 553) (cosW 606 trigTableLiteral606 553) 553
    (evenRowBound 553) = true := by
  decide +kernel

/-- At β node `554π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 554`. -/
theorem evenRow_554 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 554) (cosW 606 trigTableLiteral606 554) 554
    (evenRowBound 554) = true := by
  decide +kernel

/-- At β node `555π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 555`. -/
theorem evenRow_555 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 555) (cosW 606 trigTableLiteral606 555) 555
    (evenRowBound 555) = true := by
  decide +kernel

/-- At β node `556π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 556`. -/
theorem evenRow_556 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 556) (cosW 606 trigTableLiteral606 556) 556
    (evenRowBound 556) = true := by
  decide +kernel

/-- At β node `557π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 557`. -/
theorem evenRow_557 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 557) (cosW 606 trigTableLiteral606 557) 557
    (evenRowBound 557) = true := by
  decide +kernel

/-- At β node `558π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 558`. -/
theorem evenRow_558 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 558) (cosW 606 trigTableLiteral606 558) 558
    (evenRowBound 558) = true := by
  decide +kernel

/-- At β node `559π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 559`. -/
theorem evenRow_559 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 559) (cosW 606 trigTableLiteral606 559) 559
    (evenRowBound 559) = true := by
  decide +kernel

/-- At β node `560π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 560`. -/
theorem evenRow_560 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 560) (cosW 606 trigTableLiteral606 560) 560
    (evenRowBound 560) = true := by
  decide +kernel

/-- At β node `561π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 561`. -/
theorem evenRow_561 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 561) (cosW 606 trigTableLiteral606 561) 561
    (evenRowBound 561) = true := by
  decide +kernel

/-- At β node `562π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 562`. -/
theorem evenRow_562 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 562) (cosW 606 trigTableLiteral606 562) 562
    (evenRowBound 562) = true := by
  decide +kernel

/-- At β node `563π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 563`. -/
theorem evenRow_563 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 563) (cosW 606 trigTableLiteral606 563) 563
    (evenRowBound 563) = true := by
  decide +kernel

/-- For β rows `552 ≤ a < 564`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_552 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    552 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_552⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_553⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_554⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_555⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_556⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_557⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_558⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_559⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_560⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_561⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_562⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_563⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
