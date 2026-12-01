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
# The rows 168 to 179 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `168π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 168`. -/
theorem evenRow_168 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 168) (cosW 606 trigTableLiteral606 168) 168
    (evenRowBound 168) = true := by
  decide +kernel

/-- At β node `169π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 169`. -/
theorem evenRow_169 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 169) (cosW 606 trigTableLiteral606 169) 169
    (evenRowBound 169) = true := by
  decide +kernel

/-- At β node `170π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 170`. -/
theorem evenRow_170 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 170) (cosW 606 trigTableLiteral606 170) 170
    (evenRowBound 170) = true := by
  decide +kernel

/-- At β node `171π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 171`. -/
theorem evenRow_171 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 171) (cosW 606 trigTableLiteral606 171) 171
    (evenRowBound 171) = true := by
  decide +kernel

/-- At β node `172π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 172`. -/
theorem evenRow_172 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 172) (cosW 606 trigTableLiteral606 172) 172
    (evenRowBound 172) = true := by
  decide +kernel

/-- At β node `173π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 173`. -/
theorem evenRow_173 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 173) (cosW 606 trigTableLiteral606 173) 173
    (evenRowBound 173) = true := by
  decide +kernel

/-- At β node `174π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 174`. -/
theorem evenRow_174 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 174) (cosW 606 trigTableLiteral606 174) 174
    (evenRowBound 174) = true := by
  decide +kernel

/-- At β node `175π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 175`. -/
theorem evenRow_175 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 175) (cosW 606 trigTableLiteral606 175) 175
    (evenRowBound 175) = true := by
  decide +kernel

/-- At β node `176π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 176`. -/
theorem evenRow_176 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 176) (cosW 606 trigTableLiteral606 176) 176
    (evenRowBound 176) = true := by
  decide +kernel

/-- At β node `177π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 177`. -/
theorem evenRow_177 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 177) (cosW 606 trigTableLiteral606 177) 177
    (evenRowBound 177) = true := by
  decide +kernel

/-- At β node `178π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 178`. -/
theorem evenRow_178 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 178) (cosW 606 trigTableLiteral606 178) 178
    (evenRowBound 178) = true := by
  decide +kernel

/-- At β node `179π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 179`. -/
theorem evenRow_179 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 179) (cosW 606 trigTableLiteral606 179) 179
    (evenRowBound 179) = true := by
  decide +kernel

/-- For β rows `168 ≤ a < 180`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_168 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    168 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_168⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_169⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_170⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_171⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_172⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_173⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_174⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_175⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_176⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_177⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_178⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_179⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
