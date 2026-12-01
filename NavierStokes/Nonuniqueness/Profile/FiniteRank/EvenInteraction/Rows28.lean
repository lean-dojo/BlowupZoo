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
# The rows 336 to 347 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `336π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 336`. -/
theorem evenRow_336 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 336) (cosW 606 trigTableLiteral606 336) 336
    (evenRowBound 336) = true := by
  decide +kernel

/-- At β node `337π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 337`. -/
theorem evenRow_337 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 337) (cosW 606 trigTableLiteral606 337) 337
    (evenRowBound 337) = true := by
  decide +kernel

/-- At β node `338π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 338`. -/
theorem evenRow_338 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 338) (cosW 606 trigTableLiteral606 338) 338
    (evenRowBound 338) = true := by
  decide +kernel

/-- At β node `339π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 339`. -/
theorem evenRow_339 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 339) (cosW 606 trigTableLiteral606 339) 339
    (evenRowBound 339) = true := by
  decide +kernel

/-- At β node `340π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 340`. -/
theorem evenRow_340 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 340) (cosW 606 trigTableLiteral606 340) 340
    (evenRowBound 340) = true := by
  decide +kernel

/-- At β node `341π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 341`. -/
theorem evenRow_341 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 341) (cosW 606 trigTableLiteral606 341) 341
    (evenRowBound 341) = true := by
  decide +kernel

/-- At β node `342π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 342`. -/
theorem evenRow_342 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 342) (cosW 606 trigTableLiteral606 342) 342
    (evenRowBound 342) = true := by
  decide +kernel

/-- At β node `343π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 343`. -/
theorem evenRow_343 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 343) (cosW 606 trigTableLiteral606 343) 343
    (evenRowBound 343) = true := by
  decide +kernel

/-- At β node `344π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 344`. -/
theorem evenRow_344 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 344) (cosW 606 trigTableLiteral606 344) 344
    (evenRowBound 344) = true := by
  decide +kernel

/-- At β node `345π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 345`. -/
theorem evenRow_345 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 345) (cosW 606 trigTableLiteral606 345) 345
    (evenRowBound 345) = true := by
  decide +kernel

/-- At β node `346π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 346`. -/
theorem evenRow_346 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 346) (cosW 606 trigTableLiteral606 346) 346
    (evenRowBound 346) = true := by
  decide +kernel

/-- At β node `347π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 347`. -/
theorem evenRow_347 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 347) (cosW 606 trigTableLiteral606 347) 347
    (evenRowBound 347) = true := by
  decide +kernel

/-- For β rows `336 ≤ a < 348`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_336 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    336 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_336⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_337⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_338⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_339⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_340⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_341⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_342⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_343⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_344⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_345⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_346⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_347⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
