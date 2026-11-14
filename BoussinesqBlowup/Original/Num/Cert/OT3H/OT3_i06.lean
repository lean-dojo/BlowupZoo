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
# OT3H: chunk `ch_i06`, `D ∈ [0.032, 0.064]`

The undressed over-tilt chunk `ch_i06`, `D ∈ [0.032, 0.064]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i06`, `D ∈ [0.032, 0.064]`, part 0: 1 piece on `u ∈ [0, 0.064]`. -/
@[expose] def ot3_i06_p0 : List PieceCert := [
  { u0 := 0, len := 73786976294838208,
    lo := #[[1152883072404099456, 1579791458731564032, 558241765695516480, 32247879651134200, (-357275661293029696)],
           [1614371836939449856, 1118825923792636800, (-72096300170741360), 2797426319371017216, (-34020538031940452352)],
           [337966538716747136, (-272667744844901600), (-533099003245608704), (-3488740588940955648), 37456589913126936576]],
    hi := #[[1152921505759769856, 1657293438870363392, 592916790468206208, 30826937968559008, (-341398047393798784)],
           [1622698844603992832, 1188074400447818496, (-69061853853403856), 2678603400913354752, (-32554379846716874752)],
           [341001125892564864, 71544125997565576, (-589955846191015424), (-3133087361360233472), 35480062872062377984]],
    cuts := [0, 44675708303515205, 63122452377224709, 73786976294838208] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i06_p0_ok : ot3_i06_p0.all (checkPiece (otField3F hTab) ot3_i06_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i06`, `D ∈ [0.032, 0.064]`: 1 piece on `u ∈ [0, 0.064]`. -/
@[expose] def ot3_i06 : List PieceCert := ot3_i06_p0

/-- Every piece of chunk `ch_i06` passes `checkPiece` against `otField3F`. -/
theorem i06_all : ∀ pc ∈ ot3_i06, checkPiece (otField3F hTab) ot3_i06_P pc = true :=
  List.all_eq_true.1 ot3_i06_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.032, 0.064]`, used in the θ and positive covers. -/
@[expose]
def ch_i06 : OTChunk := ⟨0.032, 0.064, ot3_i06_P, ot3h_init, ot3_i06, 73786976294838208, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.032, 0.064]`. -/
theorem ch_i06_pos : ch_i06.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
