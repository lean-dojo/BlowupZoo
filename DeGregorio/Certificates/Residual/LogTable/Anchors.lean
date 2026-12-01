/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.AnchorLog
public import CAS.Continuum.FinCases
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Enclosures.AnchorLog
public meta import CAS.Continuum.FinCases
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Certified logarithms of the 33 shared rational anchors

The logarithms of the mesh are all reduced to those of the 33 anchors `(32 + i) / 32` in `[1, 2]`,
and each anchor gets a rational interval with dyadic endpoints here. `anchors_sound` states that
`anchors i` contains `log ((32 + i) / 32)` for every `i : Fin 33`. For each anchor, `cega [fast]`
compares the stored endpoints with FloatLib's enclosure of the logarithm.
`DeGregorio.Certificates.Residual.LogTable.Table` and
`DeGregorio.Certificates.Residual.LogTable.Entries` certify the stored table of the 16000 midpoint
logarithms from these anchors.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual.LogTable

/-- A rational interval whose endpoints enclose FloatLib's logarithm interval of anchor `i`
(degree `96`, grid precision `160`) contains the logarithm of the anchor. -/
private theorem memReal_log_logAnchorArgument {J : RationalInterval} {i : Fin 33}
    (h : J.lo ≤ (floatLibLogInterval 96 160 (logAnchorArgument i) (logAnchorArgument_pos i)).lo ∧
      (floatLibLogInterval 96 160 (logAnchorArgument i) (logAnchorArgument_pos i)).hi ≤ J.hi) :
    J.MemReal (Real.log (logAnchorArgument i)) := by
  have hs := floatLibLogInterval_sound 96 160 (logAnchorArgument i) (logAnchorArgument_pos i)
  exact ⟨(Rat.cast_le.mpr h.1).trans hs.1, hs.2.trans (Rat.cast_le.mpr h.2)⟩

/-- Outward dyadic bounds for anchor 0. -/
def anchor0 : RationalInterval where
  lo := (0 / 1 : ℚ)
  hi := (0 / 1 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor0_sound :
    anchor0.MemReal (Real.log (logAnchorArgument 0)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 1. -/
def anchor1 : RationalInterval where
  lo := (79887793313645589209745335056273 / 2596148429267413814265248164610048 : ℚ)
  hi := (159775586627291178419490670112547 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor1_sound :
    anchor1.MemReal (Real.log (logAnchorArgument 1)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 2. -/
def anchor2 : RationalInterval where
  lo := (314781033407336608609647868736921 / 5192296858534827628530496329220096 : ℚ)
  hi := (157390516703668304304823934368461 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor2_sound :
    anchor2.MemReal (Real.log (logAnchorArgument 2)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 3. -/
def anchor3 : RationalInterval where
  lo := (232646465025493477012553600503003 / 2596148429267413814265248164610048 : ℚ)
  hi := (465292930050986954025107201006007 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor3_sound :
    anchor3.MemReal (Real.log (logAnchorArgument 3)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 4. -/
def anchor4 : RationalInterval where
  lo := (305782243013667700143096473911119 / 2596148429267413814265248164610048 : ℚ)
  hi := (611564486027335400286192947822239 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor4_sound :
    anchor4.MemReal (Real.log (logAnchorArgument 4)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 5. -/
def anchor5 : RationalInterval where
  lo := (188457023407839712668755538541437 / 1298074214633706907132624082305024 : ℚ)
  hi := (753828093631358850675022154165749 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor5_sound :
    anchor5.MemReal (Real.log (logAnchorArgument 5)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 6. -/
def anchor6 : RationalInterval where
  lo := (892297549178695681967660817334855 / 5192296858534827628530496329220096 : ℚ)
  hi := (111537193647336960245957602166857 / 649037107316853453566312041152512 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor6_sound :
    anchor6.MemReal (Real.log (logAnchorArgument 6)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 7. -/
def anchor7 : RationalInterval where
  lo := (256792496407315031341435641945163 / 1298074214633706907132624082305024 : ℚ)
  hi := (1027169985629260125365742567780653 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor7_sound :
    anchor7.MemReal (Real.log (logAnchorArgument 7)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 8. -/
def anchor8 : RationalInterval where
  lo := (1158627560491076421989533300948851 / 5192296858534827628530496329220096 : ℚ)
  hi := (289656890122769105497383325237213 / 1298074214633706907132624082305024 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor8_sound :
    anchor8.MemReal (Real.log (logAnchorArgument 8)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 9. -/
def anchor9 : RationalInterval where
  lo := (1286838935273079899192797523028389 / 5192296858534827628530496329220096 : ℚ)
  hi := (643419467636539949596398761514195 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor9_sound :
    anchor9.MemReal (Real.log (logAnchorArgument 9)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 10. -/
def anchor10 : RationalInterval where
  lo := (1411960576635416718948874099891083 / 5192296858534827628530496329220096 : ℚ)
  hi := (352990144158854179737218524972771 / 1298074214633706907132624082305024 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor10_sound :
    anchor10.MemReal (Real.log (logAnchorArgument 10)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 11. -/
def anchor11 : RationalInterval where
  lo := (383534476104532383206971197949979 / 1298074214633706907132624082305024 : ℚ)
  hi := (1534137904418129532827884791799917 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor11_sound :
    anchor11.MemReal (Real.log (logAnchorArgument 11)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 12. -/
def anchor12 : RationalInterval where
  lo := (1653506307675461965046597922124237 / 5192296858534827628530496329220096 : ℚ)
  hi := (826753153837730982523298961062119 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor12_sound :
    anchor12.MemReal (Real.log (logAnchorArgument 12)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 13. -/
def anchor13 : RationalInterval where
  lo := (1770192046518411822275726248771089 / 5192296858534827628530496329220096 : ℚ)
  hi := (885096023259205911137863124385545 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor13_sound :
    anchor13.MemReal (Real.log (logAnchorArgument 13)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 14. -/
def anchor14 : RationalInterval where
  lo := (1884313054828338531802419523440573 / 5192296858534827628530496329220096 : ℚ)
  hi := (942156527414169265901209761720287 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor14_sound :
    anchor14.MemReal (Real.log (logAnchorArgument 14)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 15. -/
def anchor15 : RationalInterval where
  lo := (1995979656636153070959273659396181 / 5192296858534827628530496329220096 : ℚ)
  hi := (997989828318076535479636829698091 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor15_sound :
    anchor15.MemReal (Real.log (logAnchorArgument 15)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 16. -/
def anchor16 : RationalInterval where
  lo := (263161900884438273364162524979241 / 649037107316853453566312041152512 : ℚ)
  hi := (2105295207075506186913300199833929 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor16_sound :
    anchor16.MemReal (Real.log (logAnchorArgument 16)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 17. -/
def anchor17 : RationalInterval where
  lo := (276544583405437254701444406494991 / 649037107316853453566312041152512 : ℚ)
  hi := (2212356667243498037611555251959929 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor17_sound :
    anchor17.MemReal (Real.log (logAnchorArgument 17)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 18. -/
def anchor18 : RationalInterval where
  lo := (1158627560491076421989533300948851 / 2596148429267413814265248164610048 : ℚ)
  hi := (2317255120982152843979066601897703 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor18_sound :
    anchor18.MemReal (Real.log (logAnchorArgument 18)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 19. -/
def anchor19 : RationalInterval where
  lo := (2420076240482842795522948068570849 / 5192296858534827628530496329220096 : ℚ)
  hi := (1210038120241421397761474034285425 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor19_sound :
    anchor19.MemReal (Real.log (logAnchorArgument 19)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 20. -/
def anchor20 : RationalInterval where
  lo := (2520900706677430911992849819792343 / 5192296858534827628530496329220096 : ℚ)
  hi := (315112588334678863999106227474043 / 649037107316853453566312041152512 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor20_sound :
    anchor20.MemReal (Real.log (logAnchorArgument 20)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 21. -/
def anchor21 : RationalInterval where
  lo := (1309902294792263379829187315212287 / 2596148429267413814265248164610048 : ℚ)
  hi := (2619804589584526759658374630424575 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor21_sound :
    anchor21.MemReal (Real.log (logAnchorArgument 21)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 22. -/
def anchor22 : RationalInterval where
  lo := (1358429846551420793599746573828083 / 2596148429267413814265248164610048 : ℚ)
  hi := (2716859693102841587199493147656167 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor22_sound :
    anchor22.MemReal (Real.log (logAnchorArgument 22)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 23. -/
def anchor23 : RationalInterval where
  lo := (43939591690102162297439550360517 / 81129638414606681695789005144064 : ℚ)
  hi := (2812133868166538387036131223073089 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor23_sound :
    anchor23.MemReal (Real.log (logAnchorArgument 23)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 24. -/
def anchor24 : RationalInterval where
  lo := (2905691297683587505575981351902773 / 5192296858534827628530496329220096 : ℚ)
  hi := (1452845648841793752787990675951387 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor24_sound :
    anchor24.MemReal (Real.log (logAnchorArgument 24)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 25. -/
def anchor25 : RationalInterval where
  lo := (2997592756254201868880961017168783 / 5192296858534827628530496329220096 : ℚ)
  hi := (187349547265887616805060063573049 / 324518553658426726783156020576256 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor25_sound :
    anchor25.MemReal (Real.log (logAnchorArgument 25)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 26. -/
def anchor26 : RationalInterval where
  lo := (3087895847301486222992975409657549 / 5192296858534827628530496329220096 : ℚ)
  hi := (1543947923650743111496487704828775 / 2596148429267413814265248164610048 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor26_sound :
    anchor26.MemReal (Real.log (logAnchorArgument 26)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 27. -/
def anchor27 : RationalInterval where
  lo := (3176655219931413165329564896262339 / 5192296858534827628530496329220096 : ℚ)
  hi := (794163804982853291332391224065585 / 1298074214633706907132624082305024 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor27_sound :
    anchor27.MemReal (Real.log (logAnchorArgument 27)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 28. -/
def anchor28 : RationalInterval where
  lo := (3263922767566582608902833500782779 / 5192296858534827628530496329220096 : ℚ)
  hi := (815980691891645652225708375195695 / 1298074214633706907132624082305024 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor28_sound :
    anchor28.MemReal (Real.log (logAnchorArgument 28)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 29. -/
def anchor29 : RationalInterval where
  lo := (1674873905080813408304833268265179 / 2596148429267413814265248164610048 : ℚ)
  hi := (3349747810161626816609666536530359 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor29_sound :
    anchor29.MemReal (Real.log (logAnchorArgument 29)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 30. -/
def anchor30 : RationalInterval where
  lo := (1717088630801155849612862370008023 / 2596148429267413814265248164610048 : ℚ)
  hi := (3434177261602311699225724740016047 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor30_sound :
    anchor30.MemReal (Real.log (logAnchorArgument 30)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 31. -/
def anchor31 : RationalInterval where
  lo := (879313945927730726465543574931253 / 1298074214633706907132624082305024 : ℚ)
  hi := (3517255783710922905862174299725013 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor31_sound :
    anchor31.MemReal (Real.log (logAnchorArgument 31)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- Outward dyadic bounds for anchor 32. -/
def anchor32 : RationalInterval where
  lo := (1799512964061838486770203725922809 / 2596148429267413814265248164610048 : ℚ)
  hi := (3599025928123676973540407451845619 / 5192296858534827628530496329220096 : ℚ)
  hle := by cega [fast]

/-- The stored bounds include FloatLib’s enclosure and all grid rounding error. -/
private theorem anchor32_sound :
    anchor32.MemReal (Real.log (logAnchorArgument 32)) :=
  memReal_log_logAnchorArgument (by cega [fast])

/-- One table is shared by every mesh logarithm. -/
def anchors : Fin 33 → RationalInterval :=
  ![anchor0, anchor1, anchor2, anchor3, anchor4, anchor5, anchor6, anchor7,
    anchor8, anchor9, anchor10, anchor11, anchor12, anchor13, anchor14, anchor15,
    anchor16, anchor17, anchor18, anchor19, anchor20, anchor21, anchor22, anchor23,
    anchor24, anchor25, anchor26, anchor27, anchor28, anchor29, anchor30, anchor31,
    anchor32]

/-- Every shared anchor encloses its real logarithm. -/
theorem anchors_sound (i : Fin 33) :
    (anchors i).MemReal (Real.log (logAnchorArgument i)) := by
  fin_cases i <;> first
  | exact anchor0_sound
  | exact anchor1_sound
  | exact anchor2_sound
  | exact anchor3_sound
  | exact anchor4_sound
  | exact anchor5_sound
  | exact anchor6_sound
  | exact anchor7_sound
  | exact anchor8_sound
  | exact anchor9_sound
  | exact anchor10_sound
  | exact anchor11_sound
  | exact anchor12_sound
  | exact anchor13_sound
  | exact anchor14_sound
  | exact anchor15_sound
  | exact anchor16_sound
  | exact anchor17_sound
  | exact anchor18_sound
  | exact anchor19_sound
  | exact anchor20_sound
  | exact anchor21_sound
  | exact anchor22_sound
  | exact anchor23_sound
  | exact anchor24_sound
  | exact anchor25_sound
  | exact anchor26_sound
  | exact anchor27_sound
  | exact anchor28_sound
  | exact anchor29_sound
  | exact anchor30_sound
  | exact anchor31_sound
  | exact anchor32_sound

end DeGregorio.Certificates.Residual.LogTable
