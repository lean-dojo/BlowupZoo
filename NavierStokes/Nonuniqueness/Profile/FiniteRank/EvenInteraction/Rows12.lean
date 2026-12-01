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
# The rows 144 to 155 of the even interaction program

Every row passes its check: the guards of the first-stage vectors and of the cosine parts, and
`cb² V ≤ evenRowBound a` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- At β node `144π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 144`. -/
theorem evenRow_144 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 144) (cosW 606 trigTableLiteral606 144) 144
    (evenRowBound 144) = true := by
  decide +kernel

/-- At β node `145π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 145`. -/
theorem evenRow_145 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 145) (cosW 606 trigTableLiteral606 145) 145
    (evenRowBound 145) = true := by
  decide +kernel

/-- At β node `146π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 146`. -/
theorem evenRow_146 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 146) (cosW 606 trigTableLiteral606 146) 146
    (evenRowBound 146) = true := by
  decide +kernel

/-- At β node `147π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 147`. -/
theorem evenRow_147 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 147) (cosW 606 trigTableLiteral606 147) 147
    (evenRowBound 147) = true := by
  decide +kernel

/-- At β node `148π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 148`. -/
theorem evenRow_148 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 148) (cosW 606 trigTableLiteral606 148) 148
    (evenRowBound 148) = true := by
  decide +kernel

/-- At β node `149π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 149`. -/
theorem evenRow_149 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 149) (cosW 606 trigTableLiteral606 149) 149
    (evenRowBound 149) = true := by
  decide +kernel

/-- At β node `150π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 150`. -/
theorem evenRow_150 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 150) (cosW 606 trigTableLiteral606 150) 150
    (evenRowBound 150) = true := by
  decide +kernel

/-- At β node `151π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 151`. -/
theorem evenRow_151 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 151) (cosW 606 trigTableLiteral606 151) 151
    (evenRowBound 151) = true := by
  decide +kernel

/-- At β node `152π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 152`. -/
theorem evenRow_152 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 152) (cosW 606 trigTableLiteral606 152) 152
    (evenRowBound 152) = true := by
  decide +kernel

/-- At β node `153π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 153`. -/
theorem evenRow_153 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 153) (cosW 606 trigTableLiteral606 153) 153
    (evenRowBound 153) = true := by
  decide +kernel

/-- At β node `154π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 154`. -/
theorem evenRow_154 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 154) (cosW 606 trigTableLiteral606 154) 154
    (evenRowBound 154) = true := by
  decide +kernel

/-- At β node `155π/1212`, all six first-stage vectors and nine Laurent parts satisfy their
signed-slot guards; the squared cosine word times the integer interaction row value is at most
`evenRowBound 155`. -/
theorem evenRow_155 : evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 155) (cosW 606 trigTableLiteral606 155) 155
    (evenRowBound 155) = true := by
  decide +kernel

/-- For β rows `144 ≤ a < 156`, the first-stage and Laurent-part guards hold and the cosine-weighted
integer interaction value is at most `evenRowBound a`. -/
theorem evenRows_144 : RangeAll (fun a : Fin 607 ↦ evenKernel.rowCheck evenGuard evenStageGuard
      (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true)
    144 12 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨by norm_num, evenRow_144⟩
  | ⟨1, _⟩ => exact ⟨by norm_num, evenRow_145⟩
  | ⟨2, _⟩ => exact ⟨by norm_num, evenRow_146⟩
  | ⟨3, _⟩ => exact ⟨by norm_num, evenRow_147⟩
  | ⟨4, _⟩ => exact ⟨by norm_num, evenRow_148⟩
  | ⟨5, _⟩ => exact ⟨by norm_num, evenRow_149⟩
  | ⟨6, _⟩ => exact ⟨by norm_num, evenRow_150⟩
  | ⟨7, _⟩ => exact ⟨by norm_num, evenRow_151⟩
  | ⟨8, _⟩ => exact ⟨by norm_num, evenRow_152⟩
  | ⟨9, _⟩ => exact ⟨by norm_num, evenRow_153⟩
  | ⟨10, _⟩ => exact ⟨by norm_num, evenRow_154⟩
  | ⟨11, _⟩ => exact ⟨by norm_num, evenRow_155⟩
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
