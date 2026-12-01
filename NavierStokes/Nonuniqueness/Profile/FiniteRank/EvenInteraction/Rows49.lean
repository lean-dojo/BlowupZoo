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
# The rows 588 to 599 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `588π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 588`. -/
theorem evenRow_588 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 588) (cosW 606 trigTableLiteral606 588) 588
    (evenRowBound 588) = true := by
  decide +kernel

/-- At β node `589π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 589`. -/
theorem evenRow_589 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 589) (cosW 606 trigTableLiteral606 589) 589
    (evenRowBound 589) = true := by
  decide +kernel

/-- At β node `590π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 590`. -/
theorem evenRow_590 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 590) (cosW 606 trigTableLiteral606 590) 590
    (evenRowBound 590) = true := by
  decide +kernel

/-- At β node `591π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 591`. -/
theorem evenRow_591 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 591) (cosW 606 trigTableLiteral606 591) 591
    (evenRowBound 591) = true := by
  decide +kernel

/-- At β node `592π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 592`. -/
theorem evenRow_592 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 592) (cosW 606 trigTableLiteral606 592) 592
    (evenRowBound 592) = true := by
  decide +kernel

/-- At β node `593π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 593`. -/
theorem evenRow_593 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 593) (cosW 606 trigTableLiteral606 593) 593
    (evenRowBound 593) = true := by
  decide +kernel

/-- At β node `594π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 594`. -/
theorem evenRow_594 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 594) (cosW 606 trigTableLiteral606 594) 594
    (evenRowBound 594) = true := by
  decide +kernel

/-- At β node `595π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 595`. -/
theorem evenRow_595 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 595) (cosW 606 trigTableLiteral606 595) 595
    (evenRowBound 595) = true := by
  decide +kernel

/-- At β node `596π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 596`. -/
theorem evenRow_596 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 596) (cosW 606 trigTableLiteral606 596) 596
    (evenRowBound 596) = true := by
  decide +kernel

/-- At β node `597π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 597`. -/
theorem evenRow_597 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 597) (cosW 606 trigTableLiteral606 597) 597
    (evenRowBound 597) = true := by
  decide +kernel

/-- At β node `598π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 598`. -/
theorem evenRow_598 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 598) (cosW 606 trigTableLiteral606 598) 598
    (evenRowBound 598) = true := by
  decide +kernel

/-- At β node `599π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 599`. -/
theorem evenRow_599 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 599) (cosW 606 trigTableLiteral606 599) 599
    (evenRowBound 599) = true := by
  decide +kernel

/-- For β rows `588 ≤ a < 600`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_588 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    588 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_588⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_589⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_590⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_591⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_592⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_593⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_594⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_595⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_596⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_597⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_598⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_599⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
