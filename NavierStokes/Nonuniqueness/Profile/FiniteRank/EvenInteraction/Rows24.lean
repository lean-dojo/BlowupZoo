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
# The rows 288 to 299 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `288π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 288`. -/
theorem evenRow_288 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 288) (cosW 606 trigTableLiteral606 288) 288
    (evenRowBound 288) = true := by
  decide +kernel

/-- At β node `289π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 289`. -/
theorem evenRow_289 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 289) (cosW 606 trigTableLiteral606 289) 289
    (evenRowBound 289) = true := by
  decide +kernel

/-- At β node `290π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 290`. -/
theorem evenRow_290 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 290) (cosW 606 trigTableLiteral606 290) 290
    (evenRowBound 290) = true := by
  decide +kernel

/-- At β node `291π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 291`. -/
theorem evenRow_291 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 291) (cosW 606 trigTableLiteral606 291) 291
    (evenRowBound 291) = true := by
  decide +kernel

/-- At β node `292π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 292`. -/
theorem evenRow_292 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 292) (cosW 606 trigTableLiteral606 292) 292
    (evenRowBound 292) = true := by
  decide +kernel

/-- At β node `293π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 293`. -/
theorem evenRow_293 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 293) (cosW 606 trigTableLiteral606 293) 293
    (evenRowBound 293) = true := by
  decide +kernel

/-- At β node `294π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 294`. -/
theorem evenRow_294 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 294) (cosW 606 trigTableLiteral606 294) 294
    (evenRowBound 294) = true := by
  decide +kernel

/-- At β node `295π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 295`. -/
theorem evenRow_295 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 295) (cosW 606 trigTableLiteral606 295) 295
    (evenRowBound 295) = true := by
  decide +kernel

/-- At β node `296π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 296`. -/
theorem evenRow_296 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 296) (cosW 606 trigTableLiteral606 296) 296
    (evenRowBound 296) = true := by
  decide +kernel

/-- At β node `297π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 297`. -/
theorem evenRow_297 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 297) (cosW 606 trigTableLiteral606 297) 297
    (evenRowBound 297) = true := by
  decide +kernel

/-- At β node `298π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 298`. -/
theorem evenRow_298 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 298) (cosW 606 trigTableLiteral606 298) 298
    (evenRowBound 298) = true := by
  decide +kernel

/-- At β node `299π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 299`. -/
theorem evenRow_299 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 299) (cosW 606 trigTableLiteral606 299) 299
    (evenRowBound 299) = true := by
  decide +kernel

/-- For β rows `288 ≤ a < 300`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_288 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    288 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_288⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_289⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_290⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_291⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_292⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_293⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_294⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_295⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_296⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_297⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_298⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_299⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
