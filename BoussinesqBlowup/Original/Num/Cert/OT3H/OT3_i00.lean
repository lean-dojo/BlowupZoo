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
# OT3H: chunk `ch_i00`, `D ∈ [0.0005, 0.001]`

The undressed over-tilt chunk `ch_i00`, `D ∈ [0.0005, 0.001]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i00`, `D ∈ [0.0005, 0.001]`, part 0: 1 piece on `u ∈ [0, 0.001]`. -/
@[expose] def ot3_i00_p0 : List PieceCert := [
  { u0 := 0, len := 1152921504606847,
    lo := #[[1152883072404104064, 1614141252674925824, 576315538703145024, 626528378759486, 97954499999999984],
           [1614371836946145536, 1152633273624109184, (-1067183107979), 573519486597584, 124210249999999984],
           [337966538717569216, (-100269216088570464), (-643380037979927168), (-284805055370793280), 85717765624999984]],
    hi := #[[1152921505759770624, 1622929428868497152, 576596364226226688, (-629637767613300), (-97997749999999984)],
           [1622698844603795712, 1153190522382991616, 1098374505308, (-624165533756513), (-99824749999999984)],
           [341001125884815680, (-99656919318392912), (-635610449566406144), (-291027655203410752), (-404897484374999936)]],
    cuts := [0, 1152921504606847] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i00_p0_ok : ot3_i00_p0.all (checkPiece (otField3F hTab) ot3_i00_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i00`, `D ∈ [0.0005, 0.001]`: 1 piece on `u ∈ [0, 0.001]`. -/
@[expose] def ot3_i00 : List PieceCert := ot3_i00_p0

/-- Every piece of chunk `ch_i00` passes `checkPiece` against `otField3F`. -/
theorem i00_all : ∀ pc ∈ ot3_i00, checkPiece (otField3F hTab) ot3_i00_P pc = true :=
  List.all_eq_true.1 ot3_i00_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.0005, 0.001]`, used in the θ and positive covers. -/
@[expose]
def ch_i00 : OTChunk := ⟨0.0005, 0.001, ot3_i00_P, ot3h_init, ot3_i00, 1152921504606847, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.0005, 0.001]`. -/
theorem ch_i00_pos : ch_i00.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
