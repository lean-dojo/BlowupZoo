/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i09_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_i09`, `D ∈ [0.2, 0.3]`

The undressed over-tilt chunk `ch_i09`, `D ∈ [0.2, 0.3]`, used by sub-box SB0 in the θ and
positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/- The chain of OT3H chunk `ch_i09`, `D ∈ [0.2, 0.3]`: 2 pieces on `u ∈ [0, 0.3]`. -/

/-- Every piece of chunk `ch_i09` passes `checkPiece` against `otField3F`. -/
theorem i09_all : ∀ pc ∈ ot3_i09_p0, checkPiece (otField3F hTab) ot3_i09_P pc = true :=
  List.all_eq_true.1 ot3_i09_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.2, 0.3]`, used in the θ and positive covers. -/
@[expose]
def ch_i09 : OTChunk := ⟨0.2, 0.3, ot3_i09_P, ot3h_init, ot3_i09_p0, 345876451382054093, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.2, 0.3]`. -/
theorem ch_i09_pos : ch_i09.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
