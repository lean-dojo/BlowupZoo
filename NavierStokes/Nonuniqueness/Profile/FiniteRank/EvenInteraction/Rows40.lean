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
# The rows 480 to 491 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `480π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 480`. -/
theorem evenRow_480 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 480) (cosW 606 trigTableLiteral606 480) 480
    (evenRowBound 480) = true := by
  decide +kernel

/-- At β node `481π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 481`. -/
theorem evenRow_481 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 481) (cosW 606 trigTableLiteral606 481) 481
    (evenRowBound 481) = true := by
  decide +kernel

/-- At β node `482π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 482`. -/
theorem evenRow_482 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 482) (cosW 606 trigTableLiteral606 482) 482
    (evenRowBound 482) = true := by
  decide +kernel

/-- At β node `483π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 483`. -/
theorem evenRow_483 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 483) (cosW 606 trigTableLiteral606 483) 483
    (evenRowBound 483) = true := by
  decide +kernel

/-- At β node `484π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 484`. -/
theorem evenRow_484 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 484) (cosW 606 trigTableLiteral606 484) 484
    (evenRowBound 484) = true := by
  decide +kernel

/-- At β node `485π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 485`. -/
theorem evenRow_485 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 485) (cosW 606 trigTableLiteral606 485) 485
    (evenRowBound 485) = true := by
  decide +kernel

/-- At β node `486π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 486`. -/
theorem evenRow_486 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 486) (cosW 606 trigTableLiteral606 486) 486
    (evenRowBound 486) = true := by
  decide +kernel

/-- At β node `487π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 487`. -/
theorem evenRow_487 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 487) (cosW 606 trigTableLiteral606 487) 487
    (evenRowBound 487) = true := by
  decide +kernel

/-- At β node `488π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 488`. -/
theorem evenRow_488 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 488) (cosW 606 trigTableLiteral606 488) 488
    (evenRowBound 488) = true := by
  decide +kernel

/-- At β node `489π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 489`. -/
theorem evenRow_489 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 489) (cosW 606 trigTableLiteral606 489) 489
    (evenRowBound 489) = true := by
  decide +kernel

/-- At β node `490π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 490`. -/
theorem evenRow_490 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 490) (cosW 606 trigTableLiteral606 490) 490
    (evenRowBound 490) = true := by
  decide +kernel

/-- At β node `491π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 491`. -/
theorem evenRow_491 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 491) (cosW 606 trigTableLiteral606 491) 491
    (evenRowBound 491) = true := by
  decide +kernel

/-- For β rows `480 ≤ a < 492`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_480 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    480 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_480⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_481⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_482⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_483⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_484⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_485⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_486⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_487⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_488⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_489⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_490⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_491⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
