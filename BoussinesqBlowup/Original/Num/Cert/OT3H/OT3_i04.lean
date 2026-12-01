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
# OT3H: chunk `ch_i04`, `D ∈ [0.008, 0.016]`

The undressed over-tilt chunk `ch_i04`, `D ∈ [0.008, 0.016]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i04`, `D ∈ [0.008, 0.016]`, part 0: 1 piece on `u ∈ [0, 0.016]`. -/
@[expose] def ot3_i04_p0 : List PieceCert := [
  { u0 := 0, len := 18446744073709552,
    lo := #[[1152883072404104064, 1614141252649715200, 576316631229342528, 322507770184, (-5438171386719)],
           [1614371836946145024, 1152633275714326016, (-995329534501), 132423702371444, (-5396941711425780)],
           [337966538717569344, (-100269218603555744), (-643377809309987712), (-285591246123918400), 1429645328521728]],
    hi := #[[1152921505759769344, 1622929428904206592, 576595264755849984, (-56474893867), (-5153015136719)],
           [1622698844603795200, 1153190525034421248, (-1182809302248), 150878808192518, (-5698023315429686)],
           [341001125884825920, (-99656921856094320), (-635609888106134528), (-291268274557128704), 10048775173187254]],
    cuts := [0, 18446744073709552] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i04_p0_ok : ot3_i04_p0.all (checkPiece (otField3F hTab) ot3_i04_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i04`, `D ∈ [0.008, 0.016]`: 1 piece on `u ∈ [0, 0.016]`. -/
@[expose] def ot3_i04 : List PieceCert := ot3_i04_p0

/-- Every piece of chunk `ch_i04` passes `checkPiece` against `otField3F`. -/
theorem i04_all : ∀ pc ∈ ot3_i04, checkPiece (otField3F hTab) ot3_i04_P pc = true :=
  List.all_eq_true.1 ot3_i04_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.008, 0.016]`, used in the θ and positive covers. -/
@[expose]
def ch_i04 : OTChunk := ⟨0.008, 0.016, ot3_i04_P, ot3h_init, ot3_i04, 18446744073709552, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.008, 0.016]`. -/
theorem ch_i04_pos : ch_i04.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
