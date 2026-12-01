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
# The rows 216 to 227 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `216π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 216`. -/
theorem evenRow_216 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 216) (cosW 606 trigTableLiteral606 216) 216
    (evenRowBound 216) = true := by
  decide +kernel

/-- At β node `217π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 217`. -/
theorem evenRow_217 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 217) (cosW 606 trigTableLiteral606 217) 217
    (evenRowBound 217) = true := by
  decide +kernel

/-- At β node `218π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 218`. -/
theorem evenRow_218 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 218) (cosW 606 trigTableLiteral606 218) 218
    (evenRowBound 218) = true := by
  decide +kernel

/-- At β node `219π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 219`. -/
theorem evenRow_219 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 219) (cosW 606 trigTableLiteral606 219) 219
    (evenRowBound 219) = true := by
  decide +kernel

/-- At β node `220π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 220`. -/
theorem evenRow_220 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 220) (cosW 606 trigTableLiteral606 220) 220
    (evenRowBound 220) = true := by
  decide +kernel

/-- At β node `221π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 221`. -/
theorem evenRow_221 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 221) (cosW 606 trigTableLiteral606 221) 221
    (evenRowBound 221) = true := by
  decide +kernel

/-- At β node `222π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 222`. -/
theorem evenRow_222 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 222) (cosW 606 trigTableLiteral606 222) 222
    (evenRowBound 222) = true := by
  decide +kernel

/-- At β node `223π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 223`. -/
theorem evenRow_223 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 223) (cosW 606 trigTableLiteral606 223) 223
    (evenRowBound 223) = true := by
  decide +kernel

/-- At β node `224π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 224`. -/
theorem evenRow_224 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 224) (cosW 606 trigTableLiteral606 224) 224
    (evenRowBound 224) = true := by
  decide +kernel

/-- At β node `225π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 225`. -/
theorem evenRow_225 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 225) (cosW 606 trigTableLiteral606 225) 225
    (evenRowBound 225) = true := by
  decide +kernel

/-- At β node `226π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 226`. -/
theorem evenRow_226 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 226) (cosW 606 trigTableLiteral606 226) 226
    (evenRowBound 226) = true := by
  decide +kernel

/-- At β node `227π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 227`. -/
theorem evenRow_227 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 227) (cosW 606 trigTableLiteral606 227) 227
    (evenRowBound 227) = true := by
  decide +kernel

/-- For β rows `216 ≤ a < 228`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_216 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    216 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_216⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_217⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_218⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_219⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_220⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_221⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_222⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_223⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_224⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_225⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_226⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_227⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
