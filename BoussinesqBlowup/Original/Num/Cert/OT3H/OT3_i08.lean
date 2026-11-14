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
# OT3H: chunk `ch_i08`, `D ∈ [0.128, 0.2]`

The undressed over-tilt chunk `ch_i08`, `D ∈ [0.128, 0.2]` and its pieces, used by sub-box SB0 in
the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i08`, `D ∈ [0.128, 0.2]`, part 0: 2 pieces on `u ∈ [0, 0.2]`. -/
@[expose] def ot3_i08_p0 : List PieceCert := [
  { u0 := 0, len := 43042402838655624,
    lo := #[[1152883072400206464, 1579784300522374656, 559116983462407552, 1187095339867197, (-20349268103927232)],
           [1614371835065227264, 1118303202429450496, (-5341783275989337), 307299964500938240, (-5415044130677463040)],
           [337966538686553088, (-272067455775951840), (-610604327731750784), (-544540053144205056), 2658074042350542848]],
    hi := #[[1152921505759844608, 1657286530091672576, 593765982781114624, 436323898859356, (-7419989399761816)],
           [1622698844629632000, 1187558338720872448, (-2114107934484521), 120487644987313232, (-2098213851370013696)],
           [341001127687674496, 72101539718519440, (-660925254510575744), (-494240932943642560), 5267213256934479872]],
    cuts := [0, 43042402838655624] },
  { u0 := 43042402838655624, len := 187541898082713784,
    lo := #[[1212640993325833216, 1621004987279713280, 585940004758620032, (-366051088109692992), (-16744732048321512)],
           [1656119846219899648, 1113729962619605632, 426797982829084416, (-14306183923024949248), 43306568597162164224],
           [326935135747460416, (-307559389658843200), (-1555725935715152896), 19728582975151562752, (-57186742096705839104)]],
    hi := #[[1215621122338365952, 1701054220334980352, 621323623597000832, (-331433583799323648), (-114853433147878528)],
           [1667033602819247360, 1179062996589592320, 686384356605743104, (-16236737538332143616), 48179285639166615552],
           [342756250907091840, 28393250089288288, (-1248657319384337920), 16271391907724664832, (-47575133520657580032)]],
    cuts := [0, 16116881866483200, 30768592654195200, 46152888981292800, 64467527465932800, 88642850265657600, 105492317671526400,
      120876613998624000, 137726081404492800, 160436233125446400, 187541898082713784] }]

/-- The kernel checks these 2 pieces with `checkPiece` against `otField3F`. -/
theorem ot3_i08_p0_ok : ot3_i08_p0.all (checkPiece (otField3F hTab) ot3_i08_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i08`, `D ∈ [0.128, 0.2]`: 2 pieces on `u ∈ [0, 0.2]`. -/
@[expose] def ot3_i08 : List PieceCert := ot3_i08_p0

/-- Every piece of chunk `ch_i08` passes `checkPiece` against `otField3F`. -/
theorem i08_all : ∀ pc ∈ ot3_i08, checkPiece (otField3F hTab) ot3_i08_P pc = true :=
  List.all_eq_true.1 ot3_i08_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.128, 0.2]`, used in the θ and positive covers. -/
@[expose]
def ch_i08 : OTChunk := ⟨0.128, 0.2, ot3_i08_P, ot3h_init, ot3_i08, 230584300921369408, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.128, 0.2]`. -/
theorem ch_i08_pos : ch_i08.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
