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
# The rows 204 to 215 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `204π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 204`. -/
theorem evenRow_204 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 204) (cosW 606 trigTableLiteral606 204) 204
    (evenRowBound 204) = true := by
  decide +kernel

/-- At β node `205π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 205`. -/
theorem evenRow_205 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 205) (cosW 606 trigTableLiteral606 205) 205
    (evenRowBound 205) = true := by
  decide +kernel

/-- At β node `206π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 206`. -/
theorem evenRow_206 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 206) (cosW 606 trigTableLiteral606 206) 206
    (evenRowBound 206) = true := by
  decide +kernel

/-- At β node `207π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 207`. -/
theorem evenRow_207 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 207) (cosW 606 trigTableLiteral606 207) 207
    (evenRowBound 207) = true := by
  decide +kernel

/-- At β node `208π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 208`. -/
theorem evenRow_208 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 208) (cosW 606 trigTableLiteral606 208) 208
    (evenRowBound 208) = true := by
  decide +kernel

/-- At β node `209π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 209`. -/
theorem evenRow_209 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 209) (cosW 606 trigTableLiteral606 209) 209
    (evenRowBound 209) = true := by
  decide +kernel

/-- At β node `210π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 210`. -/
theorem evenRow_210 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 210) (cosW 606 trigTableLiteral606 210) 210
    (evenRowBound 210) = true := by
  decide +kernel

/-- At β node `211π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 211`. -/
theorem evenRow_211 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 211) (cosW 606 trigTableLiteral606 211) 211
    (evenRowBound 211) = true := by
  decide +kernel

/-- At β node `212π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 212`. -/
theorem evenRow_212 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 212) (cosW 606 trigTableLiteral606 212) 212
    (evenRowBound 212) = true := by
  decide +kernel

/-- At β node `213π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 213`. -/
theorem evenRow_213 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 213) (cosW 606 trigTableLiteral606 213) 213
    (evenRowBound 213) = true := by
  decide +kernel

/-- At β node `214π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 214`. -/
theorem evenRow_214 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 214) (cosW 606 trigTableLiteral606 214) 214
    (evenRowBound 214) = true := by
  decide +kernel

/-- At β node `215π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 215`. -/
theorem evenRow_215 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 215) (cosW 606 trigTableLiteral606 215) 215
    (evenRowBound 215) = true := by
  decide +kernel

/-- For β rows `204 ≤ a < 216`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_204 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    204 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_204⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_205⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_206⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_207⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_208⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_209⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_210⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_211⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_212⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_213⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_214⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_215⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
