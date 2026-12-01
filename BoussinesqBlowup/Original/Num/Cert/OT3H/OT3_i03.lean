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
# OT3H: chunk `ch_i03`, `D ∈ [0.004, 0.008]`

The undressed over-tilt chunk `ch_i03`, `D ∈ [0.004, 0.008]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i03`, `D ∈ [0.004, 0.008]`, part 0: 1 piece on `u ∈ [0, 0.008]`. -/
@[expose] def ot3_i03_p0 : List PieceCert := [
  { u0 := 0, len := 9223372036854776,
    lo := #[[1152883072404104064, 1614141252648683520, 576316619841315328, 1181656789969, 26468750000000],
           [1614371836946145280, 1152633273565696000, (-17515866538), 1297913540131, 19196289062500],
           [337966538717569216, (-100269216115956128), (-643378952639215872), (-285442767899551136), (-4337563629150390)]],
    hi := #[[1152921505759769600, 1622929428901864960, 576595277643263744, (-1088168908497), (-32422363281250)],
           [1622698844603794944, 1153190522396450304, 9276581776, (-7471567820), (-88079589843750)],
           [341001125884825088, (-99656919444931680), (-635610969856459264), (-291127123987612224), 4468278442382812]],
    cuts := [0, 9223372036854776] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i03_p0_ok : ot3_i03_p0.all (checkPiece (otField3F hTab) ot3_i03_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i03`, `D ∈ [0.004, 0.008]`: 1 piece on `u ∈ [0, 0.008]`. -/
@[expose] def ot3_i03 : List PieceCert := ot3_i03_p0

/-- Every piece of chunk `ch_i03` passes `checkPiece` against `otField3F`. -/
theorem i03_all : ∀ pc ∈ ot3_i03, checkPiece (otField3F hTab) ot3_i03_P pc = true :=
  List.all_eq_true.1 ot3_i03_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.004, 0.008]`, used in the θ and positive covers. -/
@[expose]
def ch_i03 : OTChunk := ⟨0.004, 0.008, ot3_i03_P, ot3h_init, ot3_i03, 9223372036854776, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.004, 0.008]`. -/
theorem ch_i03_pos : ch_i03.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
