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
# The rows 564 to 575 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `564π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 564`. -/
theorem evenRow_564 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 564) (cosW 606 trigTableLiteral606 564) 564
    (evenRowBound 564) = true := by
  decide +kernel

/-- At β node `565π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 565`. -/
theorem evenRow_565 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 565) (cosW 606 trigTableLiteral606 565) 565
    (evenRowBound 565) = true := by
  decide +kernel

/-- At β node `566π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 566`. -/
theorem evenRow_566 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 566) (cosW 606 trigTableLiteral606 566) 566
    (evenRowBound 566) = true := by
  decide +kernel

/-- At β node `567π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 567`. -/
theorem evenRow_567 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 567) (cosW 606 trigTableLiteral606 567) 567
    (evenRowBound 567) = true := by
  decide +kernel

/-- At β node `568π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 568`. -/
theorem evenRow_568 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 568) (cosW 606 trigTableLiteral606 568) 568
    (evenRowBound 568) = true := by
  decide +kernel

/-- At β node `569π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 569`. -/
theorem evenRow_569 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 569) (cosW 606 trigTableLiteral606 569) 569
    (evenRowBound 569) = true := by
  decide +kernel

/-- At β node `570π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 570`. -/
theorem evenRow_570 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 570) (cosW 606 trigTableLiteral606 570) 570
    (evenRowBound 570) = true := by
  decide +kernel

/-- At β node `571π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 571`. -/
theorem evenRow_571 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 571) (cosW 606 trigTableLiteral606 571) 571
    (evenRowBound 571) = true := by
  decide +kernel

/-- At β node `572π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 572`. -/
theorem evenRow_572 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 572) (cosW 606 trigTableLiteral606 572) 572
    (evenRowBound 572) = true := by
  decide +kernel

/-- At β node `573π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 573`. -/
theorem evenRow_573 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 573) (cosW 606 trigTableLiteral606 573) 573
    (evenRowBound 573) = true := by
  decide +kernel

/-- At β node `574π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 574`. -/
theorem evenRow_574 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 574) (cosW 606 trigTableLiteral606 574) 574
    (evenRowBound 574) = true := by
  decide +kernel

/-- At β node `575π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 575`. -/
theorem evenRow_575 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 575) (cosW 606 trigTableLiteral606 575) 575
    (evenRowBound 575) = true := by
  decide +kernel

/-- For β rows `564 ≤ a < 576`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_564 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    564 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_564⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_565⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_566⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_567⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_568⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_569⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_570⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_571⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_572⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_573⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_574⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_575⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
