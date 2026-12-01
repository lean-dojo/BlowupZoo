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
# The rows 372 to 383 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `372π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 372`. -/
theorem evenRow_372 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 372) (cosW 606 trigTableLiteral606 372) 372
    (evenRowBound 372) = true := by
  decide +kernel

/-- At β node `373π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 373`. -/
theorem evenRow_373 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 373) (cosW 606 trigTableLiteral606 373) 373
    (evenRowBound 373) = true := by
  decide +kernel

/-- At β node `374π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 374`. -/
theorem evenRow_374 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 374) (cosW 606 trigTableLiteral606 374) 374
    (evenRowBound 374) = true := by
  decide +kernel

/-- At β node `375π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 375`. -/
theorem evenRow_375 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 375) (cosW 606 trigTableLiteral606 375) 375
    (evenRowBound 375) = true := by
  decide +kernel

/-- At β node `376π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 376`. -/
theorem evenRow_376 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 376) (cosW 606 trigTableLiteral606 376) 376
    (evenRowBound 376) = true := by
  decide +kernel

/-- At β node `377π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 377`. -/
theorem evenRow_377 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 377) (cosW 606 trigTableLiteral606 377) 377
    (evenRowBound 377) = true := by
  decide +kernel

/-- At β node `378π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 378`. -/
theorem evenRow_378 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 378) (cosW 606 trigTableLiteral606 378) 378
    (evenRowBound 378) = true := by
  decide +kernel

/-- At β node `379π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 379`. -/
theorem evenRow_379 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 379) (cosW 606 trigTableLiteral606 379) 379
    (evenRowBound 379) = true := by
  decide +kernel

/-- At β node `380π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 380`. -/
theorem evenRow_380 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 380) (cosW 606 trigTableLiteral606 380) 380
    (evenRowBound 380) = true := by
  decide +kernel

/-- At β node `381π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 381`. -/
theorem evenRow_381 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 381) (cosW 606 trigTableLiteral606 381) 381
    (evenRowBound 381) = true := by
  decide +kernel

/-- At β node `382π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 382`. -/
theorem evenRow_382 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 382) (cosW 606 trigTableLiteral606 382) 382
    (evenRowBound 382) = true := by
  decide +kernel

/-- At β node `383π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 383`. -/
theorem evenRow_383 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 383) (cosW 606 trigTableLiteral606 383) 383
    (evenRowBound 383) = true := by
  decide +kernel

/-- For β rows `372 ≤ a < 384`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_372 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    372 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_372⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_373⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_374⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_375⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_376⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_377⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_378⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_379⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_380⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_381⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_382⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_383⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
