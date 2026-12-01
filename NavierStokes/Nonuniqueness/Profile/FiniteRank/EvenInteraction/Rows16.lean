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
# The rows 192 to 203 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `192π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 192`. -/
theorem evenRow_192 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 192) (cosW 606 trigTableLiteral606 192) 192
    (evenRowBound 192) = true := by
  decide +kernel

/-- At β node `193π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 193`. -/
theorem evenRow_193 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 193) (cosW 606 trigTableLiteral606 193) 193
    (evenRowBound 193) = true := by
  decide +kernel

/-- At β node `194π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 194`. -/
theorem evenRow_194 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 194) (cosW 606 trigTableLiteral606 194) 194
    (evenRowBound 194) = true := by
  decide +kernel

/-- At β node `195π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 195`. -/
theorem evenRow_195 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 195) (cosW 606 trigTableLiteral606 195) 195
    (evenRowBound 195) = true := by
  decide +kernel

/-- At β node `196π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 196`. -/
theorem evenRow_196 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 196) (cosW 606 trigTableLiteral606 196) 196
    (evenRowBound 196) = true := by
  decide +kernel

/-- At β node `197π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 197`. -/
theorem evenRow_197 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 197) (cosW 606 trigTableLiteral606 197) 197
    (evenRowBound 197) = true := by
  decide +kernel

/-- At β node `198π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 198`. -/
theorem evenRow_198 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 198) (cosW 606 trigTableLiteral606 198) 198
    (evenRowBound 198) = true := by
  decide +kernel

/-- At β node `199π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 199`. -/
theorem evenRow_199 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 199) (cosW 606 trigTableLiteral606 199) 199
    (evenRowBound 199) = true := by
  decide +kernel

/-- At β node `200π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 200`. -/
theorem evenRow_200 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 200) (cosW 606 trigTableLiteral606 200) 200
    (evenRowBound 200) = true := by
  decide +kernel

/-- At β node `201π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 201`. -/
theorem evenRow_201 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 201) (cosW 606 trigTableLiteral606 201) 201
    (evenRowBound 201) = true := by
  decide +kernel

/-- At β node `202π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 202`. -/
theorem evenRow_202 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 202) (cosW 606 trigTableLiteral606 202) 202
    (evenRowBound 202) = true := by
  decide +kernel

/-- At β node `203π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 203`. -/
theorem evenRow_203 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 203) (cosW 606 trigTableLiteral606 203) 203
    (evenRowBound 203) = true := by
  decide +kernel

/-- For β rows `192 ≤ a < 204`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_192 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    192 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_192⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_193⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_194⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_195⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_196⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_197⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_198⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_199⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_200⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_201⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_202⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_203⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
