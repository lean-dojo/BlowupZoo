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
# The rows 312 to 323 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `312π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 312`. -/
theorem evenRow_312 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 312) (cosW 606 trigTableLiteral606 312) 312
    (evenRowBound 312) = true := by
  decide +kernel

/-- At β node `313π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 313`. -/
theorem evenRow_313 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 313) (cosW 606 trigTableLiteral606 313) 313
    (evenRowBound 313) = true := by
  decide +kernel

/-- At β node `314π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 314`. -/
theorem evenRow_314 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 314) (cosW 606 trigTableLiteral606 314) 314
    (evenRowBound 314) = true := by
  decide +kernel

/-- At β node `315π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 315`. -/
theorem evenRow_315 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 315) (cosW 606 trigTableLiteral606 315) 315
    (evenRowBound 315) = true := by
  decide +kernel

/-- At β node `316π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 316`. -/
theorem evenRow_316 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 316) (cosW 606 trigTableLiteral606 316) 316
    (evenRowBound 316) = true := by
  decide +kernel

/-- At β node `317π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 317`. -/
theorem evenRow_317 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 317) (cosW 606 trigTableLiteral606 317) 317
    (evenRowBound 317) = true := by
  decide +kernel

/-- At β node `318π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 318`. -/
theorem evenRow_318 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 318) (cosW 606 trigTableLiteral606 318) 318
    (evenRowBound 318) = true := by
  decide +kernel

/-- At β node `319π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 319`. -/
theorem evenRow_319 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 319) (cosW 606 trigTableLiteral606 319) 319
    (evenRowBound 319) = true := by
  decide +kernel

/-- At β node `320π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 320`. -/
theorem evenRow_320 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 320) (cosW 606 trigTableLiteral606 320) 320
    (evenRowBound 320) = true := by
  decide +kernel

/-- At β node `321π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 321`. -/
theorem evenRow_321 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 321) (cosW 606 trigTableLiteral606 321) 321
    (evenRowBound 321) = true := by
  decide +kernel

/-- At β node `322π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 322`. -/
theorem evenRow_322 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 322) (cosW 606 trigTableLiteral606 322) 322
    (evenRowBound 322) = true := by
  decide +kernel

/-- At β node `323π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 323`. -/
theorem evenRow_323 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 323) (cosW 606 trigTableLiteral606 323) 323
    (evenRowBound 323) = true := by
  decide +kernel

/-- For β rows `312 ≤ a < 324`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_312 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    312 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_312⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_313⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_314⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_315⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_316⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_317⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_318⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_319⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_320⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_321⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_322⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_323⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
