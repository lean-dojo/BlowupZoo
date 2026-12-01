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
# The rows 180 to 191 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `180π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 180`. -/
theorem evenRow_180 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 180) (cosW 606 trigTableLiteral606 180) 180
    (evenRowBound 180) = true := by
  decide +kernel

/-- At β node `181π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 181`. -/
theorem evenRow_181 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 181) (cosW 606 trigTableLiteral606 181) 181
    (evenRowBound 181) = true := by
  decide +kernel

/-- At β node `182π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 182`. -/
theorem evenRow_182 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 182) (cosW 606 trigTableLiteral606 182) 182
    (evenRowBound 182) = true := by
  decide +kernel

/-- At β node `183π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 183`. -/
theorem evenRow_183 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 183) (cosW 606 trigTableLiteral606 183) 183
    (evenRowBound 183) = true := by
  decide +kernel

/-- At β node `184π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 184`. -/
theorem evenRow_184 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 184) (cosW 606 trigTableLiteral606 184) 184
    (evenRowBound 184) = true := by
  decide +kernel

/-- At β node `185π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 185`. -/
theorem evenRow_185 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 185) (cosW 606 trigTableLiteral606 185) 185
    (evenRowBound 185) = true := by
  decide +kernel

/-- At β node `186π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 186`. -/
theorem evenRow_186 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 186) (cosW 606 trigTableLiteral606 186) 186
    (evenRowBound 186) = true := by
  decide +kernel

/-- At β node `187π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 187`. -/
theorem evenRow_187 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 187) (cosW 606 trigTableLiteral606 187) 187
    (evenRowBound 187) = true := by
  decide +kernel

/-- At β node `188π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 188`. -/
theorem evenRow_188 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 188) (cosW 606 trigTableLiteral606 188) 188
    (evenRowBound 188) = true := by
  decide +kernel

/-- At β node `189π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 189`. -/
theorem evenRow_189 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 189) (cosW 606 trigTableLiteral606 189) 189
    (evenRowBound 189) = true := by
  decide +kernel

/-- At β node `190π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 190`. -/
theorem evenRow_190 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 190) (cosW 606 trigTableLiteral606 190) 190
    (evenRowBound 190) = true := by
  decide +kernel

/-- At β node `191π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 191`. -/
theorem evenRow_191 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 191) (cosW 606 trigTableLiteral606 191) 191
    (evenRowBound 191) = true := by
  decide +kernel

/-- For β rows `180 ≤ a < 192`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_180 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    180 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_180⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_181⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_182⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_183⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_184⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_185⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_186⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_187⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_188⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_189⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_190⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_191⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
