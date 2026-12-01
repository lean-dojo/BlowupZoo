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
# The rows 264 to 275 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `264π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 264`. -/
theorem evenRow_264 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 264) (cosW 606 trigTableLiteral606 264) 264
    (evenRowBound 264) = true := by
  decide +kernel

/-- At β node `265π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 265`. -/
theorem evenRow_265 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 265) (cosW 606 trigTableLiteral606 265) 265
    (evenRowBound 265) = true := by
  decide +kernel

/-- At β node `266π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 266`. -/
theorem evenRow_266 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 266) (cosW 606 trigTableLiteral606 266) 266
    (evenRowBound 266) = true := by
  decide +kernel

/-- At β node `267π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 267`. -/
theorem evenRow_267 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 267) (cosW 606 trigTableLiteral606 267) 267
    (evenRowBound 267) = true := by
  decide +kernel

/-- At β node `268π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 268`. -/
theorem evenRow_268 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 268) (cosW 606 trigTableLiteral606 268) 268
    (evenRowBound 268) = true := by
  decide +kernel

/-- At β node `269π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 269`. -/
theorem evenRow_269 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 269) (cosW 606 trigTableLiteral606 269) 269
    (evenRowBound 269) = true := by
  decide +kernel

/-- At β node `270π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 270`. -/
theorem evenRow_270 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 270) (cosW 606 trigTableLiteral606 270) 270
    (evenRowBound 270) = true := by
  decide +kernel

/-- At β node `271π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 271`. -/
theorem evenRow_271 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 271) (cosW 606 trigTableLiteral606 271) 271
    (evenRowBound 271) = true := by
  decide +kernel

/-- At β node `272π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 272`. -/
theorem evenRow_272 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 272) (cosW 606 trigTableLiteral606 272) 272
    (evenRowBound 272) = true := by
  decide +kernel

/-- At β node `273π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 273`. -/
theorem evenRow_273 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 273) (cosW 606 trigTableLiteral606 273) 273
    (evenRowBound 273) = true := by
  decide +kernel

/-- At β node `274π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 274`. -/
theorem evenRow_274 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 274) (cosW 606 trigTableLiteral606 274) 274
    (evenRowBound 274) = true := by
  decide +kernel

/-- At β node `275π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 275`. -/
theorem evenRow_275 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 275) (cosW 606 trigTableLiteral606 275) 275
    (evenRowBound 275) = true := by
  decide +kernel

/-- For β rows `264 ≤ a < 276`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_264 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    264 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_264⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_265⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_266⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_267⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_268⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_269⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_270⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_271⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_272⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_273⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_274⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_275⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
