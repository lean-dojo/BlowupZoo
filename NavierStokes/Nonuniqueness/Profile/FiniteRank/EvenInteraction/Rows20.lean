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
# The rows 240 to 251 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `240π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 240`. -/
theorem evenRow_240 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 240) (cosW 606 trigTableLiteral606 240) 240
    (evenRowBound 240) = true := by
  decide +kernel

/-- At β node `241π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 241`. -/
theorem evenRow_241 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 241) (cosW 606 trigTableLiteral606 241) 241
    (evenRowBound 241) = true := by
  decide +kernel

/-- At β node `242π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 242`. -/
theorem evenRow_242 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 242) (cosW 606 trigTableLiteral606 242) 242
    (evenRowBound 242) = true := by
  decide +kernel

/-- At β node `243π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 243`. -/
theorem evenRow_243 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 243) (cosW 606 trigTableLiteral606 243) 243
    (evenRowBound 243) = true := by
  decide +kernel

/-- At β node `244π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 244`. -/
theorem evenRow_244 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 244) (cosW 606 trigTableLiteral606 244) 244
    (evenRowBound 244) = true := by
  decide +kernel

/-- At β node `245π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 245`. -/
theorem evenRow_245 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 245) (cosW 606 trigTableLiteral606 245) 245
    (evenRowBound 245) = true := by
  decide +kernel

/-- At β node `246π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 246`. -/
theorem evenRow_246 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 246) (cosW 606 trigTableLiteral606 246) 246
    (evenRowBound 246) = true := by
  decide +kernel

/-- At β node `247π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 247`. -/
theorem evenRow_247 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 247) (cosW 606 trigTableLiteral606 247) 247
    (evenRowBound 247) = true := by
  decide +kernel

/-- At β node `248π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 248`. -/
theorem evenRow_248 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 248) (cosW 606 trigTableLiteral606 248) 248
    (evenRowBound 248) = true := by
  decide +kernel

/-- At β node `249π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 249`. -/
theorem evenRow_249 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 249) (cosW 606 trigTableLiteral606 249) 249
    (evenRowBound 249) = true := by
  decide +kernel

/-- At β node `250π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 250`. -/
theorem evenRow_250 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 250) (cosW 606 trigTableLiteral606 250) 250
    (evenRowBound 250) = true := by
  decide +kernel

/-- At β node `251π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 251`. -/
theorem evenRow_251 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 251) (cosW 606 trigTableLiteral606 251) 251
    (evenRowBound 251) = true := by
  decide +kernel

/-- For β rows `240 ≤ a < 252`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_240 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    240 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_240⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_241⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_242⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_243⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_244⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_245⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_246⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_247⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_248⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_249⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_250⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_251⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
