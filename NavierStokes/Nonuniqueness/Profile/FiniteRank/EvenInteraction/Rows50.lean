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
# The rows 600 to 606 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `600π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 600`. -/
theorem evenRow_600 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 600) (cosW 606 trigTableLiteral606 600) 600
    (evenRowBound 600) = true := by
  decide +kernel

/-- At β node `601π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 601`. -/
theorem evenRow_601 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 601) (cosW 606 trigTableLiteral606 601) 601
    (evenRowBound 601) = true := by
  decide +kernel

/-- At β node `602π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 602`. -/
theorem evenRow_602 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 602) (cosW 606 trigTableLiteral606 602) 602
    (evenRowBound 602) = true := by
  decide +kernel

/-- At β node `603π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 603`. -/
theorem evenRow_603 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 603) (cosW 606 trigTableLiteral606 603) 603
    (evenRowBound 603) = true := by
  decide +kernel

/-- At β node `604π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 604`. -/
theorem evenRow_604 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 604) (cosW 606 trigTableLiteral606 604) 604
    (evenRowBound 604) = true := by
  decide +kernel

/-- At β node `605π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 605`. -/
theorem evenRow_605 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 605) (cosW 606 trigTableLiteral606 605) 605
    (evenRowBound 605) = true := by
  decide +kernel

/-- At β node `606π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 606`. -/
theorem evenRow_606 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 606) (cosW 606 trigTableLiteral606 606) 606
    (evenRowBound 606) = true := by
  decide +kernel

/-- For β rows `600 ≤ a < 607`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_600 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    600 7 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_600⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_601⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_602⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_603⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_604⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_605⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_606⟩
  | ⟨n + 7, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
