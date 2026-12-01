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
# The rows 252 to 263 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `252π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 252`. -/
theorem evenRow_252 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 252) (cosW 606 trigTableLiteral606 252) 252
    (evenRowBound 252) = true := by
  decide +kernel

/-- At β node `253π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 253`. -/
theorem evenRow_253 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 253) (cosW 606 trigTableLiteral606 253) 253
    (evenRowBound 253) = true := by
  decide +kernel

/-- At β node `254π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 254`. -/
theorem evenRow_254 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 254) (cosW 606 trigTableLiteral606 254) 254
    (evenRowBound 254) = true := by
  decide +kernel

/-- At β node `255π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 255`. -/
theorem evenRow_255 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 255) (cosW 606 trigTableLiteral606 255) 255
    (evenRowBound 255) = true := by
  decide +kernel

/-- At β node `256π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 256`. -/
theorem evenRow_256 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 256) (cosW 606 trigTableLiteral606 256) 256
    (evenRowBound 256) = true := by
  decide +kernel

/-- At β node `257π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 257`. -/
theorem evenRow_257 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 257) (cosW 606 trigTableLiteral606 257) 257
    (evenRowBound 257) = true := by
  decide +kernel

/-- At β node `258π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 258`. -/
theorem evenRow_258 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 258) (cosW 606 trigTableLiteral606 258) 258
    (evenRowBound 258) = true := by
  decide +kernel

/-- At β node `259π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 259`. -/
theorem evenRow_259 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 259) (cosW 606 trigTableLiteral606 259) 259
    (evenRowBound 259) = true := by
  decide +kernel

/-- At β node `260π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 260`. -/
theorem evenRow_260 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 260) (cosW 606 trigTableLiteral606 260) 260
    (evenRowBound 260) = true := by
  decide +kernel

/-- At β node `261π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 261`. -/
theorem evenRow_261 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 261) (cosW 606 trigTableLiteral606 261) 261
    (evenRowBound 261) = true := by
  decide +kernel

/-- At β node `262π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 262`. -/
theorem evenRow_262 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 262) (cosW 606 trigTableLiteral606 262) 262
    (evenRowBound 262) = true := by
  decide +kernel

/-- At β node `263π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 263`. -/
theorem evenRow_263 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 263) (cosW 606 trigTableLiteral606 263) 263
    (evenRowBound 263) = true := by
  decide +kernel

/-- For β rows `252 ≤ a < 264`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_252 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    252 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_252⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_253⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_254⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_255⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_256⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_257⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_258⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_259⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_260⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_261⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_262⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_263⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
