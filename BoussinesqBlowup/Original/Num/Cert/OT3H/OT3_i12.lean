/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i12_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_i12`, `D ∈ [0.65, 0.9]`

The undressed over-tilt chunk `ch_i12`, `D ∈ [0.65, 0.9]`, used by sub-box SB0 in the θ and
positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/- The chain of OT3H chunk `ch_i12`, `D ∈ [0.65, 0.9]`: 4 pieces on `u ∈ [0, 0.9]`. -/

/-- Every piece of chunk `ch_i12` passes `checkPiece` against `otField3F`. -/
theorem i12_all : ∀ pc ∈ ot3_i12_p0, checkPiece (otField3F hTab) ot3_i12_P pc = true :=
  List.all_eq_true.1 ot3_i12_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.65, 0.9]`, used in the θ and positive covers. -/
@[expose]
def ch_i12 : OTChunk := ⟨0.65, 0.9, ot3_i12_P, ot3h_init, ot3_i12_p0, 1037629354146162304, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.65, 0.9]`. -/
theorem ch_i12_pos : ch_i12.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
