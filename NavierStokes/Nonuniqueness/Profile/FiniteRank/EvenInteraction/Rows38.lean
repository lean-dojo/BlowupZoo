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
# The rows 456 to 467 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `456π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 456`. -/
theorem evenRow_456 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 456) (cosW 606 trigTableLiteral606 456) 456
    (evenRowBound 456) = true := by
  decide +kernel

/-- At β node `457π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 457`. -/
theorem evenRow_457 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 457) (cosW 606 trigTableLiteral606 457) 457
    (evenRowBound 457) = true := by
  decide +kernel

/-- At β node `458π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 458`. -/
theorem evenRow_458 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 458) (cosW 606 trigTableLiteral606 458) 458
    (evenRowBound 458) = true := by
  decide +kernel

/-- At β node `459π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 459`. -/
theorem evenRow_459 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 459) (cosW 606 trigTableLiteral606 459) 459
    (evenRowBound 459) = true := by
  decide +kernel

/-- At β node `460π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 460`. -/
theorem evenRow_460 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 460) (cosW 606 trigTableLiteral606 460) 460
    (evenRowBound 460) = true := by
  decide +kernel

/-- At β node `461π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 461`. -/
theorem evenRow_461 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 461) (cosW 606 trigTableLiteral606 461) 461
    (evenRowBound 461) = true := by
  decide +kernel

/-- At β node `462π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 462`. -/
theorem evenRow_462 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 462) (cosW 606 trigTableLiteral606 462) 462
    (evenRowBound 462) = true := by
  decide +kernel

/-- At β node `463π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 463`. -/
theorem evenRow_463 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 463) (cosW 606 trigTableLiteral606 463) 463
    (evenRowBound 463) = true := by
  decide +kernel

/-- At β node `464π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 464`. -/
theorem evenRow_464 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 464) (cosW 606 trigTableLiteral606 464) 464
    (evenRowBound 464) = true := by
  decide +kernel

/-- At β node `465π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 465`. -/
theorem evenRow_465 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 465) (cosW 606 trigTableLiteral606 465) 465
    (evenRowBound 465) = true := by
  decide +kernel

/-- At β node `466π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 466`. -/
theorem evenRow_466 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 466) (cosW 606 trigTableLiteral606 466) 466
    (evenRowBound 466) = true := by
  decide +kernel

/-- At β node `467π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 467`. -/
theorem evenRow_467 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 467) (cosW 606 trigTableLiteral606 467) 467
    (evenRowBound 467) = true := by
  decide +kernel

/-- For β rows `456 ≤ a < 468`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_456 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    456 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_456⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_457⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_458⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_459⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_460⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_461⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_462⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_463⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_464⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_465⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_466⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_467⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
