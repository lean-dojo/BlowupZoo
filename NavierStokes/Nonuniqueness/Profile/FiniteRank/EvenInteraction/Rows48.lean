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
# The rows 576 to 587 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `576π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 576`. -/
theorem evenRow_576 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 576) (cosW 606 trigTableLiteral606 576) 576
    (evenRowBound 576) = true := by
  decide +kernel

/-- At β node `577π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 577`. -/
theorem evenRow_577 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 577) (cosW 606 trigTableLiteral606 577) 577
    (evenRowBound 577) = true := by
  decide +kernel

/-- At β node `578π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 578`. -/
theorem evenRow_578 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 578) (cosW 606 trigTableLiteral606 578) 578
    (evenRowBound 578) = true := by
  decide +kernel

/-- At β node `579π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 579`. -/
theorem evenRow_579 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 579) (cosW 606 trigTableLiteral606 579) 579
    (evenRowBound 579) = true := by
  decide +kernel

/-- At β node `580π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 580`. -/
theorem evenRow_580 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 580) (cosW 606 trigTableLiteral606 580) 580
    (evenRowBound 580) = true := by
  decide +kernel

/-- At β node `581π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 581`. -/
theorem evenRow_581 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 581) (cosW 606 trigTableLiteral606 581) 581
    (evenRowBound 581) = true := by
  decide +kernel

/-- At β node `582π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 582`. -/
theorem evenRow_582 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 582) (cosW 606 trigTableLiteral606 582) 582
    (evenRowBound 582) = true := by
  decide +kernel

/-- At β node `583π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 583`. -/
theorem evenRow_583 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 583) (cosW 606 trigTableLiteral606 583) 583
    (evenRowBound 583) = true := by
  decide +kernel

/-- At β node `584π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 584`. -/
theorem evenRow_584 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 584) (cosW 606 trigTableLiteral606 584) 584
    (evenRowBound 584) = true := by
  decide +kernel

/-- At β node `585π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 585`. -/
theorem evenRow_585 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 585) (cosW 606 trigTableLiteral606 585) 585
    (evenRowBound 585) = true := by
  decide +kernel

/-- At β node `586π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 586`. -/
theorem evenRow_586 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 586) (cosW 606 trigTableLiteral606 586) 586
    (evenRowBound 586) = true := by
  decide +kernel

/-- At β node `587π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 587`. -/
theorem evenRow_587 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 587) (cosW 606 trigTableLiteral606 587) 587
    (evenRowBound 587) = true := by
  decide +kernel

/-- For β rows `576 ≤ a < 588`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_576 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    576 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_576⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_577⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_578⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_579⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_580⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_581⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_582⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_583⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_584⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_585⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_586⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_587⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
