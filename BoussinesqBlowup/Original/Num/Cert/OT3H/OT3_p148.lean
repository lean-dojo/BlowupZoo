/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p148_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_p148`, `D ∈ [1.48, 1.5]`

The undressed over-tilt chunk `ch_p148`, `D ∈ [1.48, 1.5]`, used by sub-box SB0 in the θ and
positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- The chain of OT3H chunk `ch_p148`, `D ∈ [1.48, 1.5]`: 4 pieces on `u ∈ [0, 1.5]`. -/
@[expose] def ot3_p148 : List PieceCert := ot3_p148_p0

/-- Every piece of chunk `ch_p148` passes `checkPiece` against `otField3F`. -/
theorem p148_all : ∀ pc ∈ ot3_p148, checkPiece (otField3F hTab) ot3_p148_P pc = true :=
  List.all_eq_true.1 ot3_p148_p0_ok

/-- The undressed over-tilt chunk `D ∈ [1.48, 1.5]`, used in the θ and positive covers. -/
@[expose]
def ch_p148 : OTChunk := ⟨1.48, 1.5, ot3_p148_P, ot3h_init, ot3_p148, 1729382256910270464, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.48, 1.5]`. -/
theorem ch_p148_pos : ch_p148.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
