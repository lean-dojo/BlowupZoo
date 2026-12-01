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
# The rows 276 to 287 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `276π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 276`. -/
theorem evenRow_276 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 276) (cosW 606 trigTableLiteral606 276) 276
    (evenRowBound 276) = true := by
  decide +kernel

/-- At β node `277π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 277`. -/
theorem evenRow_277 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 277) (cosW 606 trigTableLiteral606 277) 277
    (evenRowBound 277) = true := by
  decide +kernel

/-- At β node `278π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 278`. -/
theorem evenRow_278 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 278) (cosW 606 trigTableLiteral606 278) 278
    (evenRowBound 278) = true := by
  decide +kernel

/-- At β node `279π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 279`. -/
theorem evenRow_279 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 279) (cosW 606 trigTableLiteral606 279) 279
    (evenRowBound 279) = true := by
  decide +kernel

/-- At β node `280π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 280`. -/
theorem evenRow_280 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 280) (cosW 606 trigTableLiteral606 280) 280
    (evenRowBound 280) = true := by
  decide +kernel

/-- At β node `281π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 281`. -/
theorem evenRow_281 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 281) (cosW 606 trigTableLiteral606 281) 281
    (evenRowBound 281) = true := by
  decide +kernel

/-- At β node `282π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 282`. -/
theorem evenRow_282 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 282) (cosW 606 trigTableLiteral606 282) 282
    (evenRowBound 282) = true := by
  decide +kernel

/-- At β node `283π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 283`. -/
theorem evenRow_283 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 283) (cosW 606 trigTableLiteral606 283) 283
    (evenRowBound 283) = true := by
  decide +kernel

/-- At β node `284π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 284`. -/
theorem evenRow_284 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 284) (cosW 606 trigTableLiteral606 284) 284
    (evenRowBound 284) = true := by
  decide +kernel

/-- At β node `285π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 285`. -/
theorem evenRow_285 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 285) (cosW 606 trigTableLiteral606 285) 285
    (evenRowBound 285) = true := by
  decide +kernel

/-- At β node `286π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 286`. -/
theorem evenRow_286 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 286) (cosW 606 trigTableLiteral606 286) 286
    (evenRowBound 286) = true := by
  decide +kernel

/-- At β node `287π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 287`. -/
theorem evenRow_287 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 287) (cosW 606 trigTableLiteral606 287) 287
    (evenRowBound 287) = true := by
  decide +kernel

/-- For β rows `276 ≤ a < 288`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_276 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    276 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_276⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_277⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_278⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_279⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_280⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_281⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_282⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_283⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_284⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_285⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_286⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_287⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
