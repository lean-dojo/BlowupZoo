/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i10_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_i10`, `D ∈ [0.3, 0.45]`

The undressed over-tilt chunk `ch_i10`, `D ∈ [0.3, 0.45]`, used by sub-box SB0 in the θ and
positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/- The chain of OT3H chunk `ch_i10`, `D ∈ [0.3, 0.45]`: 2 pieces on `u ∈ [0, 0.45]`. -/

/-- Every piece of chunk `ch_i10` passes `checkPiece` against `otField3F`. -/
theorem i10_all : ∀ pc ∈ ot3_i10_p0, checkPiece (otField3F hTab) ot3_i10_P pc = true :=
  List.all_eq_true.1 ot3_i10_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.3, 0.45]`, used in the θ and positive covers. -/
@[expose]
def ch_i10 : OTChunk := ⟨0.3, 0.45, ot3_i10_P, ot3h_init, ot3_i10_p0, 518814677073081152, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.3, 0.45]`. -/
theorem ch_i10_pos : ch_i10.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
