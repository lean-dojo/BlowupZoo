/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field7
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field8
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field9
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues.Field18
import Mathlib.Tactic.FinCases

/-!
# The values of the exterior program

The values `extValue exteriorLiterals j k` and the sums `coeffAbsSumNat j k` of the 19 fields
(the modules `ExteriorValues.Field<j>`) as tables.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The values of the exterior program. -/
def extValueTable : Fin 19 → Fin 3 → ℤ := ![
  ![1645885639945270650084586925271759344751,
    94162507766151175348466061917755697447,
    192194677033306237179793527834419850409],
  ![364929119736307969139629065400305426713,
    139756861322672765743812024749609331998,
    38904802983870918372915959196694170779],
  ![134687315156353533672264409154673380293,
    58353798954346633316147339337350047576,
    21130390497736878194471725497372065856],
  ![253802421603726176831060384582111071085,
    32232176991243273242101510896351431360,
    41854524290015443858583951114016236401],
  ![87669076305635238442187900866215715258,
    31144171711190514888443750379442752160,
    27270485524579744113026244108000141123],
  ![149739865855819598376613814224111042797,
    23621703081591145121645074282177744693,
    21062367623265968887627280161874552477],
  ![262333282555780306471173430138697357962,
    27916577514512817834739902276240645650,
    29973103267688967226325692518948360144],
  ![238229389803014612659948713195095523090,
    40049286372747139801241519222357194788,
    27518394865892421593879481512513554270],
  ![120887687641499656788438948149925717711,
    19614604987833634598054033672943203474,
    18497229864662286898591647748231414560],
  ![21029711918407533317997344531370344302,
    39179226184866318272975695294570355712,
    11892244065262653118482877176221296806],
  ![55809410735834797395863261805679710089,
    41688927008510224640953384910442362569,
    15230432165200242727170741978611801137],
  ![91637871706138425846604019181821925375,
    21428507379353399296877533830656333512,
    18140846245183976530643525243271944902],
  ![65576040585874813972873580398688876850,
    30105736061856671351956831706170646796,
    16647860236653894498113673250474800761],
  ![33763477662046545201083555881472428591,
    13830909476932916956636523798113851941,
    18137723274776595084559629147722888936],
  ![14305075844714852136091114906700412888,
    32761223242392730432467318788676333362,
    12434104805343573340794356427443426533],
  ![50048451991304689195896567771372298310,
    17476392953569516477115977153299525693,
    15602549336425835393460549888306979758],
  ![83531036451753782984269464923874488028,
    14948587313375214034471231709745148256,
    17361445741843674820153637646095185004],
  ![16630295301629696911395969352101882429,
    12972739563138457554617704441796674239,
    13300473356487716115786921704258761244],
  ![79508889341893594451718966742211917584,
    14429982906282776212863269936281448323,
    16165324402240553444530780247836899578]]

/-- The absolute coefficient sums. -/
def coeffAbsSumTable : Fin 19 → Fin 3 → ℕ := ![
  ![1246445250, 543197313, 96252746],
  ![529857448, 388657448, 78132522],
  ![337358674, 309603165, 49968261],
  ![386983034, 267833993, 49822739],
  ![400807098, 280177225, 62075315],
  ![366247776, 299419015, 47878828],
  ![383978179, 290325117, 46907583],
  ![407036699, 283243704, 48780751],
  ![414600822, 274835209, 47386518],
  ![345211080, 292310790, 49379896],
  ![315341302, 290369795, 48530970],
  ![342512070, 274712129, 47252296],
  ![358077693, 255434006, 43694706],
  ![238063063, 208825699, 43911137],
  ![309996415, 268737320, 45699107],
  ![287450988, 261212397, 42844839],
  ![305500571, 251155214, 42281638],
  ![200338030, 180797450, 35192590],
  ![317570988, 240328859, 42569329]]

/-- For each of the 19 intermediate-table fields and three components, `extValueTable` stores the
integer exterior quadratic program. -/
theorem extValue_eq_table (j : Fin 19) (k : Fin 3) :
    extValue exteriorLiterals j k = extValueTable j k := by
  fin_cases j <;> fin_cases k
  exacts [extValue_0_0, extValue_0_1, extValue_0_2, extValue_1_0, extValue_1_1, extValue_1_2,
    extValue_2_0, extValue_2_1, extValue_2_2, extValue_3_0, extValue_3_1, extValue_3_2,
    extValue_4_0, extValue_4_1, extValue_4_2, extValue_5_0, extValue_5_1, extValue_5_2,
    extValue_6_0, extValue_6_1, extValue_6_2, extValue_7_0, extValue_7_1, extValue_7_2,
    extValue_8_0, extValue_8_1, extValue_8_2, extValue_9_0, extValue_9_1, extValue_9_2,
    extValue_10_0, extValue_10_1, extValue_10_2, extValue_11_0, extValue_11_1, extValue_11_2,
    extValue_12_0, extValue_12_1, extValue_12_2, extValue_13_0, extValue_13_1, extValue_13_2,
    extValue_14_0, extValue_14_1, extValue_14_2, extValue_15_0, extValue_15_1, extValue_15_2,
    extValue_16_0, extValue_16_1, extValue_16_2, extValue_17_0, extValue_17_1, extValue_17_2,
    extValue_18_0, extValue_18_1, extValue_18_2]

/-- For each of the 19 intermediate-table fields and three components, `coeffAbsSumTable` stores the
absolute sum of the 301 by 150 coefficient numerators. -/
theorem coeffAbsSumNat_eq_table (j : Fin 19) (k : Fin 3) :
    coeffAbsSumNat j k = coeffAbsSumTable j k := by
  fin_cases j <;> fin_cases k
  exacts [coeffAbsSumNat_0_0, coeffAbsSumNat_0_1, coeffAbsSumNat_0_2, coeffAbsSumNat_1_0,
    coeffAbsSumNat_1_1, coeffAbsSumNat_1_2, coeffAbsSumNat_2_0, coeffAbsSumNat_2_1,
    coeffAbsSumNat_2_2, coeffAbsSumNat_3_0, coeffAbsSumNat_3_1, coeffAbsSumNat_3_2,
    coeffAbsSumNat_4_0, coeffAbsSumNat_4_1, coeffAbsSumNat_4_2, coeffAbsSumNat_5_0,
    coeffAbsSumNat_5_1, coeffAbsSumNat_5_2, coeffAbsSumNat_6_0, coeffAbsSumNat_6_1,
    coeffAbsSumNat_6_2, coeffAbsSumNat_7_0, coeffAbsSumNat_7_1, coeffAbsSumNat_7_2,
    coeffAbsSumNat_8_0, coeffAbsSumNat_8_1, coeffAbsSumNat_8_2, coeffAbsSumNat_9_0,
    coeffAbsSumNat_9_1, coeffAbsSumNat_9_2, coeffAbsSumNat_10_0, coeffAbsSumNat_10_1,
    coeffAbsSumNat_10_2, coeffAbsSumNat_11_0, coeffAbsSumNat_11_1, coeffAbsSumNat_11_2,
    coeffAbsSumNat_12_0, coeffAbsSumNat_12_1, coeffAbsSumNat_12_2, coeffAbsSumNat_13_0,
    coeffAbsSumNat_13_1, coeffAbsSumNat_13_2, coeffAbsSumNat_14_0, coeffAbsSumNat_14_1,
    coeffAbsSumNat_14_2, coeffAbsSumNat_15_0, coeffAbsSumNat_15_1, coeffAbsSumNat_15_2,
    coeffAbsSumNat_16_0, coeffAbsSumNat_16_1, coeffAbsSumNat_16_2, coeffAbsSumNat_17_0,
    coeffAbsSumNat_17_1, coeffAbsSumNat_17_2, coeffAbsSumNat_18_0, coeffAbsSumNat_18_1,
    coeffAbsSumNat_18_2]

end NavierStokes.Nonuniqueness.FiniteRank
