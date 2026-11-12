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
# OT3H: chunk `ch_i02`, `D ∈ [0.002, 0.004]`

The undressed over-tilt chunk `ch_i02`, `D ∈ [0.002, 0.004]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i02`, `D ∈ [0.002, 0.004]`, part 0: 1 piece on `u ∈ [0, 0.004]`. -/
@[expose] def ot3_i02_p0 : List PieceCert := [
  { u0 := 0, len := 4611686018427388,
    lo := #[[1152883072404104064, 1614141252651447552, 576316569468218304, 9309767464808, 439429687500000],
           [1614371836946145280, 1152633273571260288, (-71514132654), 10873793781099, 253242187500000],
           [337966538717569344, (-100269216110443136), (-643379005837731328), (-285433692696896608), (-4023793457031250)]],
    hi := #[[1152921505759769856, 1622929428896320768, 576595329682250624, (-9811310240627), (-372324218750000)],
           [1622698844603794944, 1153190522372646656, 67993618776, (-9611391561476), (-398359375000000)],
           [341001125884823808, (-99656919439516512), (-635610929105639296), (-291131757219189888), 3655102783203124]],
    cuts := [0, 4611686018427388] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i02_p0_ok : ot3_i02_p0.all (checkPiece (otField3F hTab) ot3_i02_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i02`, `D ∈ [0.002, 0.004]`: 1 piece on `u ∈ [0, 0.004]`. -/
@[expose] def ot3_i02 : List PieceCert := ot3_i02_p0

/-- Every piece of chunk `ch_i02` passes `checkPiece` against `otField3F`. -/
theorem i02_all : ∀ pc ∈ ot3_i02, checkPiece (otField3F hTab) ot3_i02_P pc = true :=
  List.all_eq_true.1 ot3_i02_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.002, 0.004]`, used in the θ and positive covers. -/
@[expose]
def ch_i02 : OTChunk := ⟨0.002, 0.004, ot3_i02_P, ot3h_init, ot3_i02, 4611686018427388, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.002, 0.004]`. -/
theorem ch_i02_pos : ch_i02.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
