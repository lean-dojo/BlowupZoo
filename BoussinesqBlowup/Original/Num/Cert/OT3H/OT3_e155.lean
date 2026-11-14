/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_e155_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_e155`, `D = 1.55`

The undressed over-tilt chunk `ch_e155`, `D = 1.55`, used by sub-box SB0 in the separate negative
check at `D = 1.55`, with its check `negOK` at `1.55`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- The chain of OT3H chunk `ch_e155`, `D = 1.55`: 6 pieces on `u ∈ [0, 1.55]`. -/
@[expose] def ot3_e155 : List PieceCert := ot3_e155_p0

/-- Every piece of chunk `ch_e155` passes `checkPiece` against `otField3F`. -/
theorem e155_all : ∀ pc ∈ ot3_e155, checkPiece (otField3F hTab) ot3_e155_P pc = true :=
  List.all_eq_true.1 ot3_e155_p0_ok

/-- The undressed over-tilt chunk `D = 1.55`, used in the separate negative check at `D = 1.55`. -/
@[expose]
def ch_e155 : OTChunk := ⟨1.55, 1.55, ot3_e155_P, ot3h_init, ot3_e155, 1787028332140612864, ONE⟩
/-- `negOK`: the landing slope is negative for `D = 1.55`. -/
theorem ch_e155_neg : ch_e155.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
