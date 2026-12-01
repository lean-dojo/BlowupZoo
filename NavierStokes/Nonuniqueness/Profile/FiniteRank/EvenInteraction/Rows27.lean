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
# The rows 324 to 335 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `324π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 324`. -/
theorem evenRow_324 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 324) (cosW 606 trigTableLiteral606 324) 324
    (evenRowBound 324) = true := by
  decide +kernel

/-- At β node `325π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 325`. -/
theorem evenRow_325 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 325) (cosW 606 trigTableLiteral606 325) 325
    (evenRowBound 325) = true := by
  decide +kernel

/-- At β node `326π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 326`. -/
theorem evenRow_326 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 326) (cosW 606 trigTableLiteral606 326) 326
    (evenRowBound 326) = true := by
  decide +kernel

/-- At β node `327π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 327`. -/
theorem evenRow_327 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 327) (cosW 606 trigTableLiteral606 327) 327
    (evenRowBound 327) = true := by
  decide +kernel

/-- At β node `328π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 328`. -/
theorem evenRow_328 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 328) (cosW 606 trigTableLiteral606 328) 328
    (evenRowBound 328) = true := by
  decide +kernel

/-- At β node `329π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 329`. -/
theorem evenRow_329 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 329) (cosW 606 trigTableLiteral606 329) 329
    (evenRowBound 329) = true := by
  decide +kernel

/-- At β node `330π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 330`. -/
theorem evenRow_330 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 330) (cosW 606 trigTableLiteral606 330) 330
    (evenRowBound 330) = true := by
  decide +kernel

/-- At β node `331π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 331`. -/
theorem evenRow_331 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 331) (cosW 606 trigTableLiteral606 331) 331
    (evenRowBound 331) = true := by
  decide +kernel

/-- At β node `332π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 332`. -/
theorem evenRow_332 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 332) (cosW 606 trigTableLiteral606 332) 332
    (evenRowBound 332) = true := by
  decide +kernel

/-- At β node `333π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 333`. -/
theorem evenRow_333 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 333) (cosW 606 trigTableLiteral606 333) 333
    (evenRowBound 333) = true := by
  decide +kernel

/-- At β node `334π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 334`. -/
theorem evenRow_334 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 334) (cosW 606 trigTableLiteral606 334) 334
    (evenRowBound 334) = true := by
  decide +kernel

/-- At β node `335π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 335`. -/
theorem evenRow_335 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 335) (cosW 606 trigTableLiteral606 335) 335
    (evenRowBound 335) = true := by
  decide +kernel

/-- For β rows `324 ≤ a < 336`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_324 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    324 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_324⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_325⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_326⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_327⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_328⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_329⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_330⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_331⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_332⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_333⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_334⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_335⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
