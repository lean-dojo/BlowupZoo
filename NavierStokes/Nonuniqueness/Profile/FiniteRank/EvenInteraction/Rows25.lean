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
# The rows 300 to 311 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `300π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 300`. -/
theorem evenRow_300 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 300) (cosW 606 trigTableLiteral606 300) 300
    (evenRowBound 300) = true := by
  decide +kernel

/-- At β node `301π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 301`. -/
theorem evenRow_301 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 301) (cosW 606 trigTableLiteral606 301) 301
    (evenRowBound 301) = true := by
  decide +kernel

/-- At β node `302π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 302`. -/
theorem evenRow_302 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 302) (cosW 606 trigTableLiteral606 302) 302
    (evenRowBound 302) = true := by
  decide +kernel

/-- At β node `303π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 303`. -/
theorem evenRow_303 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 303) (cosW 606 trigTableLiteral606 303) 303
    (evenRowBound 303) = true := by
  decide +kernel

/-- At β node `304π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 304`. -/
theorem evenRow_304 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 304) (cosW 606 trigTableLiteral606 304) 304
    (evenRowBound 304) = true := by
  decide +kernel

/-- At β node `305π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 305`. -/
theorem evenRow_305 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 305) (cosW 606 trigTableLiteral606 305) 305
    (evenRowBound 305) = true := by
  decide +kernel

/-- At β node `306π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 306`. -/
theorem evenRow_306 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 306) (cosW 606 trigTableLiteral606 306) 306
    (evenRowBound 306) = true := by
  decide +kernel

/-- At β node `307π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 307`. -/
theorem evenRow_307 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 307) (cosW 606 trigTableLiteral606 307) 307
    (evenRowBound 307) = true := by
  decide +kernel

/-- At β node `308π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 308`. -/
theorem evenRow_308 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 308) (cosW 606 trigTableLiteral606 308) 308
    (evenRowBound 308) = true := by
  decide +kernel

/-- At β node `309π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 309`. -/
theorem evenRow_309 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 309) (cosW 606 trigTableLiteral606 309) 309
    (evenRowBound 309) = true := by
  decide +kernel

/-- At β node `310π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 310`. -/
theorem evenRow_310 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 310) (cosW 606 trigTableLiteral606 310) 310
    (evenRowBound 310) = true := by
  decide +kernel

/-- At β node `311π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 311`. -/
theorem evenRow_311 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 311) (cosW 606 trigTableLiteral606 311) 311
    (evenRowBound 311) = true := by
  decide +kernel

/-- For β rows `300 ≤ a < 312`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_300 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    300 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_300⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_301⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_302⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_303⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_304⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_305⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_306⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_307⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_308⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_309⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_310⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_311⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
