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
# The rows 384 to 395 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `384π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 384`. -/
theorem evenRow_384 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 384) (cosW 606 trigTableLiteral606 384) 384
    (evenRowBound 384) = true := by
  decide +kernel

/-- At β node `385π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 385`. -/
theorem evenRow_385 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 385) (cosW 606 trigTableLiteral606 385) 385
    (evenRowBound 385) = true := by
  decide +kernel

/-- At β node `386π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 386`. -/
theorem evenRow_386 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 386) (cosW 606 trigTableLiteral606 386) 386
    (evenRowBound 386) = true := by
  decide +kernel

/-- At β node `387π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 387`. -/
theorem evenRow_387 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 387) (cosW 606 trigTableLiteral606 387) 387
    (evenRowBound 387) = true := by
  decide +kernel

/-- At β node `388π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 388`. -/
theorem evenRow_388 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 388) (cosW 606 trigTableLiteral606 388) 388
    (evenRowBound 388) = true := by
  decide +kernel

/-- At β node `389π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 389`. -/
theorem evenRow_389 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 389) (cosW 606 trigTableLiteral606 389) 389
    (evenRowBound 389) = true := by
  decide +kernel

/-- At β node `390π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 390`. -/
theorem evenRow_390 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 390) (cosW 606 trigTableLiteral606 390) 390
    (evenRowBound 390) = true := by
  decide +kernel

/-- At β node `391π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 391`. -/
theorem evenRow_391 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 391) (cosW 606 trigTableLiteral606 391) 391
    (evenRowBound 391) = true := by
  decide +kernel

/-- At β node `392π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 392`. -/
theorem evenRow_392 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 392) (cosW 606 trigTableLiteral606 392) 392
    (evenRowBound 392) = true := by
  decide +kernel

/-- At β node `393π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 393`. -/
theorem evenRow_393 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 393) (cosW 606 trigTableLiteral606 393) 393
    (evenRowBound 393) = true := by
  decide +kernel

/-- At β node `394π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 394`. -/
theorem evenRow_394 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 394) (cosW 606 trigTableLiteral606 394) 394
    (evenRowBound 394) = true := by
  decide +kernel

/-- At β node `395π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 395`. -/
theorem evenRow_395 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 395) (cosW 606 trigTableLiteral606 395) 395
    (evenRowBound 395) = true := by
  decide +kernel

/-- For β rows `384 ≤ a < 396`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_384 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    384 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_384⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_385⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_386⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_387⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_388⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_389⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_390⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_391⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_392⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_393⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_394⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_395⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
