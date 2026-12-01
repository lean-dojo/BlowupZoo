/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.FlatStepTableData
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_Params
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_i01`, `D ∈ [0.001, 0.002]`

The undressed over-tilt chunk `ch_i01`, `D ∈ [0.001, 0.002]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i01`, `D ∈ [0.001, 0.002]`, part 0: 1 piece on `u ∈ [0, 0.002]`. -/
@[expose] def ot3_i01_p0 : List PieceCert := [
  { u0 := 0, len := 2305843009213694,
    lo := #[[1152883072404104064, 1614141252661035008, 576316363180938368, 75245303347758, 7280718749999999],
           [1614371836946145536, 1152633273537342208, (-270140575744), 74338039800857, 7142343749999999],
           [337966538717569280, (-100269216101780960), (-643379213914334592), (-285363090037966304), 1126224609375000]],
    hi := #[[1152921505759769600, 1622929428890277632, 576595531560321408, (-76347175936468), (-6417218749999999)],
           [1622698844603794688, 1153190522397904896, 286020498287, (-87127108800228), (-4095687500000000)],
           [341001125884821376, (-99656919411252256), (-635610801161784064), (-291145077234139008), (-14532404296874998)]],
    cuts := [0, 2305843009213694] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i01_p0_ok : ot3_i01_p0.all (checkPiece (otField3F hTab) ot3_i01_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i01`, `D ∈ [0.001, 0.002]`: 1 piece on `u ∈ [0, 0.002]`. -/
@[expose] def ot3_i01 : List PieceCert := ot3_i01_p0

/-- Every piece of chunk `ch_i01` passes `checkPiece` against `otField3F`. -/
theorem i01_all : ∀ pc ∈ ot3_i01, checkPiece (otField3F hTab) ot3_i01_P pc = true :=
  List.all_eq_true.1 ot3_i01_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.001, 0.002]`, used in the θ and positive covers. -/
@[expose]
def ch_i01 : OTChunk := ⟨0.001, 0.002, ot3_i01_P, ot3h_init, ot3_i01, 2305843009213694, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.001, 0.002]`. -/
theorem ch_i01_pos : ch_i01.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
