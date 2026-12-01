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
# The rows 348 to 359 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `348π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 348`. -/
theorem evenRow_348 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 348) (cosW 606 trigTableLiteral606 348) 348
    (evenRowBound 348) = true := by
  decide +kernel

/-- At β node `349π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 349`. -/
theorem evenRow_349 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 349) (cosW 606 trigTableLiteral606 349) 349
    (evenRowBound 349) = true := by
  decide +kernel

/-- At β node `350π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 350`. -/
theorem evenRow_350 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 350) (cosW 606 trigTableLiteral606 350) 350
    (evenRowBound 350) = true := by
  decide +kernel

/-- At β node `351π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 351`. -/
theorem evenRow_351 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 351) (cosW 606 trigTableLiteral606 351) 351
    (evenRowBound 351) = true := by
  decide +kernel

/-- At β node `352π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 352`. -/
theorem evenRow_352 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 352) (cosW 606 trigTableLiteral606 352) 352
    (evenRowBound 352) = true := by
  decide +kernel

/-- At β node `353π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 353`. -/
theorem evenRow_353 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 353) (cosW 606 trigTableLiteral606 353) 353
    (evenRowBound 353) = true := by
  decide +kernel

/-- At β node `354π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 354`. -/
theorem evenRow_354 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 354) (cosW 606 trigTableLiteral606 354) 354
    (evenRowBound 354) = true := by
  decide +kernel

/-- At β node `355π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 355`. -/
theorem evenRow_355 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 355) (cosW 606 trigTableLiteral606 355) 355
    (evenRowBound 355) = true := by
  decide +kernel

/-- At β node `356π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 356`. -/
theorem evenRow_356 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 356) (cosW 606 trigTableLiteral606 356) 356
    (evenRowBound 356) = true := by
  decide +kernel

/-- At β node `357π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 357`. -/
theorem evenRow_357 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 357) (cosW 606 trigTableLiteral606 357) 357
    (evenRowBound 357) = true := by
  decide +kernel

/-- At β node `358π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 358`. -/
theorem evenRow_358 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 358) (cosW 606 trigTableLiteral606 358) 358
    (evenRowBound 358) = true := by
  decide +kernel

/-- At β node `359π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 359`. -/
theorem evenRow_359 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 359) (cosW 606 trigTableLiteral606 359) 359
    (evenRowBound 359) = true := by
  decide +kernel

/-- For β rows `348 ≤ a < 360`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_348 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    348 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_348⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_349⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_350⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_351⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_352⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_353⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_354⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_355⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_356⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_357⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_358⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_359⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
