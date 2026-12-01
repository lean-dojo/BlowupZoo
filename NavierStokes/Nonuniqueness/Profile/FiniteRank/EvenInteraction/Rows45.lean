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
# The rows 540 to 551 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `540π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 540`. -/
theorem evenRow_540 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 540) (cosW 606 trigTableLiteral606 540) 540
    (evenRowBound 540) = true := by
  decide +kernel

/-- At β node `541π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 541`. -/
theorem evenRow_541 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 541) (cosW 606 trigTableLiteral606 541) 541
    (evenRowBound 541) = true := by
  decide +kernel

/-- At β node `542π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 542`. -/
theorem evenRow_542 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 542) (cosW 606 trigTableLiteral606 542) 542
    (evenRowBound 542) = true := by
  decide +kernel

/-- At β node `543π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 543`. -/
theorem evenRow_543 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 543) (cosW 606 trigTableLiteral606 543) 543
    (evenRowBound 543) = true := by
  decide +kernel

/-- At β node `544π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 544`. -/
theorem evenRow_544 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 544) (cosW 606 trigTableLiteral606 544) 544
    (evenRowBound 544) = true := by
  decide +kernel

/-- At β node `545π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 545`. -/
theorem evenRow_545 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 545) (cosW 606 trigTableLiteral606 545) 545
    (evenRowBound 545) = true := by
  decide +kernel

/-- At β node `546π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 546`. -/
theorem evenRow_546 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 546) (cosW 606 trigTableLiteral606 546) 546
    (evenRowBound 546) = true := by
  decide +kernel

/-- At β node `547π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 547`. -/
theorem evenRow_547 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 547) (cosW 606 trigTableLiteral606 547) 547
    (evenRowBound 547) = true := by
  decide +kernel

/-- At β node `548π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 548`. -/
theorem evenRow_548 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 548) (cosW 606 trigTableLiteral606 548) 548
    (evenRowBound 548) = true := by
  decide +kernel

/-- At β node `549π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 549`. -/
theorem evenRow_549 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 549) (cosW 606 trigTableLiteral606 549) 549
    (evenRowBound 549) = true := by
  decide +kernel

/-- At β node `550π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 550`. -/
theorem evenRow_550 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 550) (cosW 606 trigTableLiteral606 550) 550
    (evenRowBound 550) = true := by
  decide +kernel

/-- At β node `551π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 551`. -/
theorem evenRow_551 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 551) (cosW 606 trigTableLiteral606 551) 551
    (evenRowBound 551) = true := by
  decide +kernel

/-- For β rows `540 ≤ a < 552`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_540 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    540 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_540⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_541⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_542⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_543⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_544⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_545⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_546⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_547⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_548⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_549⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_550⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_551⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
