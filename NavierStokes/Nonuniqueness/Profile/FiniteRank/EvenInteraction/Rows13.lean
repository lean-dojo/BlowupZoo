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
# The rows 156 to 167 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `156π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 156`. -/
theorem evenRow_156 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 156) (cosW 606 trigTableLiteral606 156) 156
    (evenRowBound 156) = true := by
  decide +kernel

/-- At β node `157π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 157`. -/
theorem evenRow_157 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 157) (cosW 606 trigTableLiteral606 157) 157
    (evenRowBound 157) = true := by
  decide +kernel

/-- At β node `158π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 158`. -/
theorem evenRow_158 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 158) (cosW 606 trigTableLiteral606 158) 158
    (evenRowBound 158) = true := by
  decide +kernel

/-- At β node `159π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 159`. -/
theorem evenRow_159 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 159) (cosW 606 trigTableLiteral606 159) 159
    (evenRowBound 159) = true := by
  decide +kernel

/-- At β node `160π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 160`. -/
theorem evenRow_160 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 160) (cosW 606 trigTableLiteral606 160) 160
    (evenRowBound 160) = true := by
  decide +kernel

/-- At β node `161π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 161`. -/
theorem evenRow_161 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 161) (cosW 606 trigTableLiteral606 161) 161
    (evenRowBound 161) = true := by
  decide +kernel

/-- At β node `162π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 162`. -/
theorem evenRow_162 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 162) (cosW 606 trigTableLiteral606 162) 162
    (evenRowBound 162) = true := by
  decide +kernel

/-- At β node `163π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 163`. -/
theorem evenRow_163 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 163) (cosW 606 trigTableLiteral606 163) 163
    (evenRowBound 163) = true := by
  decide +kernel

/-- At β node `164π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 164`. -/
theorem evenRow_164 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 164) (cosW 606 trigTableLiteral606 164) 164
    (evenRowBound 164) = true := by
  decide +kernel

/-- At β node `165π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 165`. -/
theorem evenRow_165 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 165) (cosW 606 trigTableLiteral606 165) 165
    (evenRowBound 165) = true := by
  decide +kernel

/-- At β node `166π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 166`. -/
theorem evenRow_166 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 166) (cosW 606 trigTableLiteral606 166) 166
    (evenRowBound 166) = true := by
  decide +kernel

/-- At β node `167π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 167`. -/
theorem evenRow_167 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 167) (cosW 606 trigTableLiteral606 167) 167
    (evenRowBound 167) = true := by
  decide +kernel

/-- For β rows `156 ≤ a < 168`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_156 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    156 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_156⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_157⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_158⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_159⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_160⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_161⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_162⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_163⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_164⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_165⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_166⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_167⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
