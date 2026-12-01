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
# The rows 420 to 431 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `420π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 420`. -/
theorem evenRow_420 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 420) (cosW 606 trigTableLiteral606 420) 420
    (evenRowBound 420) = true := by
  decide +kernel

/-- At β node `421π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 421`. -/
theorem evenRow_421 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 421) (cosW 606 trigTableLiteral606 421) 421
    (evenRowBound 421) = true := by
  decide +kernel

/-- At β node `422π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 422`. -/
theorem evenRow_422 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 422) (cosW 606 trigTableLiteral606 422) 422
    (evenRowBound 422) = true := by
  decide +kernel

/-- At β node `423π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 423`. -/
theorem evenRow_423 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 423) (cosW 606 trigTableLiteral606 423) 423
    (evenRowBound 423) = true := by
  decide +kernel

/-- At β node `424π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 424`. -/
theorem evenRow_424 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 424) (cosW 606 trigTableLiteral606 424) 424
    (evenRowBound 424) = true := by
  decide +kernel

/-- At β node `425π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 425`. -/
theorem evenRow_425 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 425) (cosW 606 trigTableLiteral606 425) 425
    (evenRowBound 425) = true := by
  decide +kernel

/-- At β node `426π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 426`. -/
theorem evenRow_426 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 426) (cosW 606 trigTableLiteral606 426) 426
    (evenRowBound 426) = true := by
  decide +kernel

/-- At β node `427π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 427`. -/
theorem evenRow_427 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 427) (cosW 606 trigTableLiteral606 427) 427
    (evenRowBound 427) = true := by
  decide +kernel

/-- At β node `428π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 428`. -/
theorem evenRow_428 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 428) (cosW 606 trigTableLiteral606 428) 428
    (evenRowBound 428) = true := by
  decide +kernel

/-- At β node `429π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 429`. -/
theorem evenRow_429 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 429) (cosW 606 trigTableLiteral606 429) 429
    (evenRowBound 429) = true := by
  decide +kernel

/-- At β node `430π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 430`. -/
theorem evenRow_430 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 430) (cosW 606 trigTableLiteral606 430) 430
    (evenRowBound 430) = true := by
  decide +kernel

/-- At β node `431π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 431`. -/
theorem evenRow_431 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 431) (cosW 606 trigTableLiteral606 431) 431
    (evenRowBound 431) = true := by
  decide +kernel

/-- For β rows `420 ≤ a < 432`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_420 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    420 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_420⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_421⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_422⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_423⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_424⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_425⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_426⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_427⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_428⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_429⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_430⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_431⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
