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
# The rows 396 to 407 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `396π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 396`. -/
theorem evenRow_396 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 396) (cosW 606 trigTableLiteral606 396) 396
    (evenRowBound 396) = true := by
  decide +kernel

/-- At β node `397π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 397`. -/
theorem evenRow_397 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 397) (cosW 606 trigTableLiteral606 397) 397
    (evenRowBound 397) = true := by
  decide +kernel

/-- At β node `398π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 398`. -/
theorem evenRow_398 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 398) (cosW 606 trigTableLiteral606 398) 398
    (evenRowBound 398) = true := by
  decide +kernel

/-- At β node `399π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 399`. -/
theorem evenRow_399 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 399) (cosW 606 trigTableLiteral606 399) 399
    (evenRowBound 399) = true := by
  decide +kernel

/-- At β node `400π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 400`. -/
theorem evenRow_400 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 400) (cosW 606 trigTableLiteral606 400) 400
    (evenRowBound 400) = true := by
  decide +kernel

/-- At β node `401π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 401`. -/
theorem evenRow_401 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 401) (cosW 606 trigTableLiteral606 401) 401
    (evenRowBound 401) = true := by
  decide +kernel

/-- At β node `402π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 402`. -/
theorem evenRow_402 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 402) (cosW 606 trigTableLiteral606 402) 402
    (evenRowBound 402) = true := by
  decide +kernel

/-- At β node `403π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 403`. -/
theorem evenRow_403 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 403) (cosW 606 trigTableLiteral606 403) 403
    (evenRowBound 403) = true := by
  decide +kernel

/-- At β node `404π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 404`. -/
theorem evenRow_404 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 404) (cosW 606 trigTableLiteral606 404) 404
    (evenRowBound 404) = true := by
  decide +kernel

/-- At β node `405π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 405`. -/
theorem evenRow_405 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 405) (cosW 606 trigTableLiteral606 405) 405
    (evenRowBound 405) = true := by
  decide +kernel

/-- At β node `406π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 406`. -/
theorem evenRow_406 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 406) (cosW 606 trigTableLiteral606 406) 406
    (evenRowBound 406) = true := by
  decide +kernel

/-- At β node `407π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 407`. -/
theorem evenRow_407 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 407) (cosW 606 trigTableLiteral606 407) 407
    (evenRowBound 407) = true := by
  decide +kernel

/-- For β rows `396 ≤ a < 408`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_396 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    396 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_396⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_397⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_398⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_399⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_400⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_401⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_402⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_403⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_404⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_405⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_406⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_407⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
