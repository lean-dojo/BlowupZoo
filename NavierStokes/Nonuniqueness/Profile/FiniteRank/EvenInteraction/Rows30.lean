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
# The rows 360 to 371 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `360π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 360`. -/
theorem evenRow_360 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 360) (cosW 606 trigTableLiteral606 360) 360
    (evenRowBound 360) = true := by
  decide +kernel

/-- At β node `361π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 361`. -/
theorem evenRow_361 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 361) (cosW 606 trigTableLiteral606 361) 361
    (evenRowBound 361) = true := by
  decide +kernel

/-- At β node `362π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 362`. -/
theorem evenRow_362 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 362) (cosW 606 trigTableLiteral606 362) 362
    (evenRowBound 362) = true := by
  decide +kernel

/-- At β node `363π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 363`. -/
theorem evenRow_363 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 363) (cosW 606 trigTableLiteral606 363) 363
    (evenRowBound 363) = true := by
  decide +kernel

/-- At β node `364π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 364`. -/
theorem evenRow_364 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 364) (cosW 606 trigTableLiteral606 364) 364
    (evenRowBound 364) = true := by
  decide +kernel

/-- At β node `365π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 365`. -/
theorem evenRow_365 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 365) (cosW 606 trigTableLiteral606 365) 365
    (evenRowBound 365) = true := by
  decide +kernel

/-- At β node `366π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 366`. -/
theorem evenRow_366 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 366) (cosW 606 trigTableLiteral606 366) 366
    (evenRowBound 366) = true := by
  decide +kernel

/-- At β node `367π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 367`. -/
theorem evenRow_367 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 367) (cosW 606 trigTableLiteral606 367) 367
    (evenRowBound 367) = true := by
  decide +kernel

/-- At β node `368π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 368`. -/
theorem evenRow_368 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 368) (cosW 606 trigTableLiteral606 368) 368
    (evenRowBound 368) = true := by
  decide +kernel

/-- At β node `369π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 369`. -/
theorem evenRow_369 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 369) (cosW 606 trigTableLiteral606 369) 369
    (evenRowBound 369) = true := by
  decide +kernel

/-- At β node `370π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 370`. -/
theorem evenRow_370 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 370) (cosW 606 trigTableLiteral606 370) 370
    (evenRowBound 370) = true := by
  decide +kernel

/-- At β node `371π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 371`. -/
theorem evenRow_371 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 371) (cosW 606 trigTableLiteral606 371) 371
    (evenRowBound 371) = true := by
  decide +kernel

/-- For β rows `360 ≤ a < 372`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_360 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    360 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_360⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_361⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_362⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_363⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_364⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_365⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_366⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_367⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_368⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_369⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_370⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_371⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
