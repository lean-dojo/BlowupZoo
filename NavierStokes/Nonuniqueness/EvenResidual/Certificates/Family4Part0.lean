/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family4
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 4, indices 0 to 74

Every stored row of the even family `4` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 0`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_0_check :
    evFam4_0 = evenFamRow 4 0 ∧ signedGuardCheck 160 71 302 evFam4_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 1`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_1_check :
    evFam4_1 = evenFamRow 4 1 ∧ signedGuardCheck 160 71 302 evFam4_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 2`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_2_check :
    evFam4_2 = evenFamRow 4 2 ∧ signedGuardCheck 160 71 302 evFam4_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 3`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_3_check :
    evFam4_3 = evenFamRow 4 3 ∧ signedGuardCheck 160 71 302 evFam4_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 4`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_4_check :
    evFam4_4 = evenFamRow 4 4 ∧ signedGuardCheck 160 71 302 evFam4_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 5`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_5_check :
    evFam4_5 = evenFamRow 4 5 ∧ signedGuardCheck 160 71 302 evFam4_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 6`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_6_check :
    evFam4_6 = evenFamRow 4 6 ∧ signedGuardCheck 160 71 302 evFam4_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 7`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_7_check :
    evFam4_7 = evenFamRow 4 7 ∧ signedGuardCheck 160 71 302 evFam4_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 8`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_8_check :
    evFam4_8 = evenFamRow 4 8 ∧ signedGuardCheck 160 71 302 evFam4_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 9`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_9_check :
    evFam4_9 = evenFamRow 4 9 ∧ signedGuardCheck 160 71 302 evFam4_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 10`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_10_check :
    evFam4_10 = evenFamRow 4 10 ∧ signedGuardCheck 160 71 302 evFam4_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 11`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_11_check :
    evFam4_11 = evenFamRow 4 11 ∧ signedGuardCheck 160 71 302 evFam4_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 12`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_12_check :
    evFam4_12 = evenFamRow 4 12 ∧ signedGuardCheck 160 71 302 evFam4_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 13`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_13_check :
    evFam4_13 = evenFamRow 4 13 ∧ signedGuardCheck 160 71 302 evFam4_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 14`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_14_check :
    evFam4_14 = evenFamRow 4 14 ∧ signedGuardCheck 160 71 302 evFam4_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 15`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_15_check :
    evFam4_15 = evenFamRow 4 15 ∧ signedGuardCheck 160 71 302 evFam4_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 16`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_16_check :
    evFam4_16 = evenFamRow 4 16 ∧ signedGuardCheck 160 71 302 evFam4_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 17`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_17_check :
    evFam4_17 = evenFamRow 4 17 ∧ signedGuardCheck 160 71 302 evFam4_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 18`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_18_check :
    evFam4_18 = evenFamRow 4 18 ∧ signedGuardCheck 160 71 302 evFam4_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 19`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_19_check :
    evFam4_19 = evenFamRow 4 19 ∧ signedGuardCheck 160 71 302 evFam4_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 20`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_20_check :
    evFam4_20 = evenFamRow 4 20 ∧ signedGuardCheck 160 71 302 evFam4_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 21`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_21_check :
    evFam4_21 = evenFamRow 4 21 ∧ signedGuardCheck 160 71 302 evFam4_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 22`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_22_check :
    evFam4_22 = evenFamRow 4 22 ∧ signedGuardCheck 160 71 302 evFam4_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 23`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_23_check :
    evFam4_23 = evenFamRow 4 23 ∧ signedGuardCheck 160 71 302 evFam4_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 24`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_24_check :
    evFam4_24 = evenFamRow 4 24 ∧ signedGuardCheck 160 71 302 evFam4_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 25`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_25_check :
    evFam4_25 = evenFamRow 4 25 ∧ signedGuardCheck 160 71 302 evFam4_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 26`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_26_check :
    evFam4_26 = evenFamRow 4 26 ∧ signedGuardCheck 160 71 302 evFam4_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 27`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_27_check :
    evFam4_27 = evenFamRow 4 27 ∧ signedGuardCheck 160 71 302 evFam4_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 28`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_28_check :
    evFam4_28 = evenFamRow 4 28 ∧ signedGuardCheck 160 71 302 evFam4_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 29`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_29_check :
    evFam4_29 = evenFamRow 4 29 ∧ signedGuardCheck 160 71 302 evFam4_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 30`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_30_check :
    evFam4_30 = evenFamRow 4 30 ∧ signedGuardCheck 160 71 302 evFam4_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 31`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_31_check :
    evFam4_31 = evenFamRow 4 31 ∧ signedGuardCheck 160 71 302 evFam4_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 32`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_32_check :
    evFam4_32 = evenFamRow 4 32 ∧ signedGuardCheck 160 71 302 evFam4_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 33`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_33_check :
    evFam4_33 = evenFamRow 4 33 ∧ signedGuardCheck 160 71 302 evFam4_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 34`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_34_check :
    evFam4_34 = evenFamRow 4 34 ∧ signedGuardCheck 160 71 302 evFam4_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 35`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_35_check :
    evFam4_35 = evenFamRow 4 35 ∧ signedGuardCheck 160 71 302 evFam4_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 36`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_36_check :
    evFam4_36 = evenFamRow 4 36 ∧ signedGuardCheck 160 71 302 evFam4_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 37`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_37_check :
    evFam4_37 = evenFamRow 4 37 ∧ signedGuardCheck 160 71 302 evFam4_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 38`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_38_check :
    evFam4_38 = evenFamRow 4 38 ∧ signedGuardCheck 160 71 302 evFam4_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 39`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_39_check :
    evFam4_39 = evenFamRow 4 39 ∧ signedGuardCheck 160 71 302 evFam4_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 40`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_40_check :
    evFam4_40 = evenFamRow 4 40 ∧ signedGuardCheck 160 71 302 evFam4_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 41`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_41_check :
    evFam4_41 = evenFamRow 4 41 ∧ signedGuardCheck 160 71 302 evFam4_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 42`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_42_check :
    evFam4_42 = evenFamRow 4 42 ∧ signedGuardCheck 160 71 302 evFam4_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 43`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_43_check :
    evFam4_43 = evenFamRow 4 43 ∧ signedGuardCheck 160 71 302 evFam4_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 44`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_44_check :
    evFam4_44 = evenFamRow 4 44 ∧ signedGuardCheck 160 71 302 evFam4_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 45`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_45_check :
    evFam4_45 = evenFamRow 4 45 ∧ signedGuardCheck 160 71 302 evFam4_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 46`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_46_check :
    evFam4_46 = evenFamRow 4 46 ∧ signedGuardCheck 160 71 302 evFam4_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 47`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_47_check :
    evFam4_47 = evenFamRow 4 47 ∧ signedGuardCheck 160 71 302 evFam4_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 48`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_48_check :
    evFam4_48 = evenFamRow 4 48 ∧ signedGuardCheck 160 71 302 evFam4_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 49`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_49_check :
    evFam4_49 = evenFamRow 4 49 ∧ signedGuardCheck 160 71 302 evFam4_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 50`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_50_check :
    evFam4_50 = evenFamRow 4 50 ∧ signedGuardCheck 160 71 302 evFam4_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 51`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_51_check :
    evFam4_51 = evenFamRow 4 51 ∧ signedGuardCheck 160 71 302 evFam4_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 52`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_52_check :
    evFam4_52 = evenFamRow 4 52 ∧ signedGuardCheck 160 71 302 evFam4_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 53`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_53_check :
    evFam4_53 = evenFamRow 4 53 ∧ signedGuardCheck 160 71 302 evFam4_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 54`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_54_check :
    evFam4_54 = evenFamRow 4 54 ∧ signedGuardCheck 160 71 302 evFam4_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 55`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_55_check :
    evFam4_55 = evenFamRow 4 55 ∧ signedGuardCheck 160 71 302 evFam4_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 56`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_56_check :
    evFam4_56 = evenFamRow 4 56 ∧ signedGuardCheck 160 71 302 evFam4_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 57`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_57_check :
    evFam4_57 = evenFamRow 4 57 ∧ signedGuardCheck 160 71 302 evFam4_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 58`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_58_check :
    evFam4_58 = evenFamRow 4 58 ∧ signedGuardCheck 160 71 302 evFam4_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 59`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_59_check :
    evFam4_59 = evenFamRow 4 59 ∧ signedGuardCheck 160 71 302 evFam4_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 60`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_60_check :
    evFam4_60 = evenFamRow 4 60 ∧ signedGuardCheck 160 71 302 evFam4_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 61`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_61_check :
    evFam4_61 = evenFamRow 4 61 ∧ signedGuardCheck 160 71 302 evFam4_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 62`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_62_check :
    evFam4_62 = evenFamRow 4 62 ∧ signedGuardCheck 160 71 302 evFam4_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 63`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_63_check :
    evFam4_63 = evenFamRow 4 63 ∧ signedGuardCheck 160 71 302 evFam4_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 64`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_64_check :
    evFam4_64 = evenFamRow 4 64 ∧ signedGuardCheck 160 71 302 evFam4_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 65`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_65_check :
    evFam4_65 = evenFamRow 4 65 ∧ signedGuardCheck 160 71 302 evFam4_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 66`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_66_check :
    evFam4_66 = evenFamRow 4 66 ∧ signedGuardCheck 160 71 302 evFam4_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 67`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_67_check :
    evFam4_67 = evenFamRow 4 67 ∧ signedGuardCheck 160 71 302 evFam4_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 68`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_68_check :
    evFam4_68 = evenFamRow 4 68 ∧ signedGuardCheck 160 71 302 evFam4_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 69`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_69_check :
    evFam4_69 = evenFamRow 4 69 ∧ signedGuardCheck 160 71 302 evFam4_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 70`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_70_check :
    evFam4_70 = evenFamRow 4 70 ∧ signedGuardCheck 160 71 302 evFam4_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 71`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_71_check :
    evFam4_71 = evenFamRow 4 71 ∧ signedGuardCheck 160 71 302 evFam4_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 72`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_72_check :
    evFam4_72 = evenFamRow 4 72 ∧ signedGuardCheck 160 71 302 evFam4_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 73`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_73_check :
    evFam4_73 = evenFamRow 4 73 ∧ signedGuardCheck 160 71 302 evFam4_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 74`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_74_check :
    evFam4_74 = evenFamRow 4 74 ∧ signedGuardCheck 160 71 302 evFam4_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
