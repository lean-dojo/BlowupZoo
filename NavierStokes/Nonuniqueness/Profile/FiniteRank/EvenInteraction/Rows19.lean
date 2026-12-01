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
# The rows 228 to 239 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `228π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 228`. -/
theorem evenRow_228 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 228) (cosW 606 trigTableLiteral606 228) 228
    (evenRowBound 228) = true := by
  decide +kernel

/-- At β node `229π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 229`. -/
theorem evenRow_229 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 229) (cosW 606 trigTableLiteral606 229) 229
    (evenRowBound 229) = true := by
  decide +kernel

/-- At β node `230π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 230`. -/
theorem evenRow_230 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 230) (cosW 606 trigTableLiteral606 230) 230
    (evenRowBound 230) = true := by
  decide +kernel

/-- At β node `231π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 231`. -/
theorem evenRow_231 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 231) (cosW 606 trigTableLiteral606 231) 231
    (evenRowBound 231) = true := by
  decide +kernel

/-- At β node `232π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 232`. -/
theorem evenRow_232 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 232) (cosW 606 trigTableLiteral606 232) 232
    (evenRowBound 232) = true := by
  decide +kernel

/-- At β node `233π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 233`. -/
theorem evenRow_233 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 233) (cosW 606 trigTableLiteral606 233) 233
    (evenRowBound 233) = true := by
  decide +kernel

/-- At β node `234π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 234`. -/
theorem evenRow_234 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 234) (cosW 606 trigTableLiteral606 234) 234
    (evenRowBound 234) = true := by
  decide +kernel

/-- At β node `235π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 235`. -/
theorem evenRow_235 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 235) (cosW 606 trigTableLiteral606 235) 235
    (evenRowBound 235) = true := by
  decide +kernel

/-- At β node `236π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 236`. -/
theorem evenRow_236 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 236) (cosW 606 trigTableLiteral606 236) 236
    (evenRowBound 236) = true := by
  decide +kernel

/-- At β node `237π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 237`. -/
theorem evenRow_237 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 237) (cosW 606 trigTableLiteral606 237) 237
    (evenRowBound 237) = true := by
  decide +kernel

/-- At β node `238π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 238`. -/
theorem evenRow_238 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 238) (cosW 606 trigTableLiteral606 238) 238
    (evenRowBound 238) = true := by
  decide +kernel

/-- At β node `239π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 239`. -/
theorem evenRow_239 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 239) (cosW 606 trigTableLiteral606 239) 239
    (evenRowBound 239) = true := by
  decide +kernel

/-- For β rows `228 ≤ a < 240`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_228 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    228 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_228⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_229⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_230⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_231⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_232⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_233⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_234⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_235⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_236⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_237⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_238⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_239⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
