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
# The rows 504 to 515 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `504π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 504`. -/
theorem evenRow_504 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 504) (cosW 606 trigTableLiteral606 504) 504
    (evenRowBound 504) = true := by
  decide +kernel

/-- At β node `505π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 505`. -/
theorem evenRow_505 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 505) (cosW 606 trigTableLiteral606 505) 505
    (evenRowBound 505) = true := by
  decide +kernel

/-- At β node `506π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 506`. -/
theorem evenRow_506 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 506) (cosW 606 trigTableLiteral606 506) 506
    (evenRowBound 506) = true := by
  decide +kernel

/-- At β node `507π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 507`. -/
theorem evenRow_507 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 507) (cosW 606 trigTableLiteral606 507) 507
    (evenRowBound 507) = true := by
  decide +kernel

/-- At β node `508π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 508`. -/
theorem evenRow_508 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 508) (cosW 606 trigTableLiteral606 508) 508
    (evenRowBound 508) = true := by
  decide +kernel

/-- At β node `509π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 509`. -/
theorem evenRow_509 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 509) (cosW 606 trigTableLiteral606 509) 509
    (evenRowBound 509) = true := by
  decide +kernel

/-- At β node `510π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 510`. -/
theorem evenRow_510 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 510) (cosW 606 trigTableLiteral606 510) 510
    (evenRowBound 510) = true := by
  decide +kernel

/-- At β node `511π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 511`. -/
theorem evenRow_511 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 511) (cosW 606 trigTableLiteral606 511) 511
    (evenRowBound 511) = true := by
  decide +kernel

/-- At β node `512π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 512`. -/
theorem evenRow_512 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 512) (cosW 606 trigTableLiteral606 512) 512
    (evenRowBound 512) = true := by
  decide +kernel

/-- At β node `513π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 513`. -/
theorem evenRow_513 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 513) (cosW 606 trigTableLiteral606 513) 513
    (evenRowBound 513) = true := by
  decide +kernel

/-- At β node `514π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 514`. -/
theorem evenRow_514 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 514) (cosW 606 trigTableLiteral606 514) 514
    (evenRowBound 514) = true := by
  decide +kernel

/-- At β node `515π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 515`. -/
theorem evenRow_515 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 515) (cosW 606 trigTableLiteral606 515) 515
    (evenRowBound 515) = true := by
  decide +kernel

/-- For β rows `504 ≤ a < 516`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_504 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    504 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_504⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_505⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_506⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_507⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_508⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_509⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_510⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_511⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_512⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_513⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_514⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_515⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
