/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family5
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 5, indices 0 to 74

Every stored row of the even family `5` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 0`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_0_check :
    evFam5_0 = evenFamRow 5 0 ∧ signedGuardCheck 160 71 302 evFam5_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 1`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_1_check :
    evFam5_1 = evenFamRow 5 1 ∧ signedGuardCheck 160 71 302 evFam5_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 2`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_2_check :
    evFam5_2 = evenFamRow 5 2 ∧ signedGuardCheck 160 71 302 evFam5_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 3`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_3_check :
    evFam5_3 = evenFamRow 5 3 ∧ signedGuardCheck 160 71 302 evFam5_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 4`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_4_check :
    evFam5_4 = evenFamRow 5 4 ∧ signedGuardCheck 160 71 302 evFam5_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 5`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_5_check :
    evFam5_5 = evenFamRow 5 5 ∧ signedGuardCheck 160 71 302 evFam5_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 6`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_6_check :
    evFam5_6 = evenFamRow 5 6 ∧ signedGuardCheck 160 71 302 evFam5_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 7`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_7_check :
    evFam5_7 = evenFamRow 5 7 ∧ signedGuardCheck 160 71 302 evFam5_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 8`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_8_check :
    evFam5_8 = evenFamRow 5 8 ∧ signedGuardCheck 160 71 302 evFam5_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 9`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_9_check :
    evFam5_9 = evenFamRow 5 9 ∧ signedGuardCheck 160 71 302 evFam5_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 10`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_10_check :
    evFam5_10 = evenFamRow 5 10 ∧ signedGuardCheck 160 71 302 evFam5_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 11`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_11_check :
    evFam5_11 = evenFamRow 5 11 ∧ signedGuardCheck 160 71 302 evFam5_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 12`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_12_check :
    evFam5_12 = evenFamRow 5 12 ∧ signedGuardCheck 160 71 302 evFam5_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 13`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_13_check :
    evFam5_13 = evenFamRow 5 13 ∧ signedGuardCheck 160 71 302 evFam5_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 14`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_14_check :
    evFam5_14 = evenFamRow 5 14 ∧ signedGuardCheck 160 71 302 evFam5_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 15`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_15_check :
    evFam5_15 = evenFamRow 5 15 ∧ signedGuardCheck 160 71 302 evFam5_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 16`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_16_check :
    evFam5_16 = evenFamRow 5 16 ∧ signedGuardCheck 160 71 302 evFam5_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 17`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_17_check :
    evFam5_17 = evenFamRow 5 17 ∧ signedGuardCheck 160 71 302 evFam5_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 18`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_18_check :
    evFam5_18 = evenFamRow 5 18 ∧ signedGuardCheck 160 71 302 evFam5_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 19`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_19_check :
    evFam5_19 = evenFamRow 5 19 ∧ signedGuardCheck 160 71 302 evFam5_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 20`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_20_check :
    evFam5_20 = evenFamRow 5 20 ∧ signedGuardCheck 160 71 302 evFam5_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 21`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_21_check :
    evFam5_21 = evenFamRow 5 21 ∧ signedGuardCheck 160 71 302 evFam5_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 22`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_22_check :
    evFam5_22 = evenFamRow 5 22 ∧ signedGuardCheck 160 71 302 evFam5_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 23`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_23_check :
    evFam5_23 = evenFamRow 5 23 ∧ signedGuardCheck 160 71 302 evFam5_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 24`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_24_check :
    evFam5_24 = evenFamRow 5 24 ∧ signedGuardCheck 160 71 302 evFam5_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 25`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_25_check :
    evFam5_25 = evenFamRow 5 25 ∧ signedGuardCheck 160 71 302 evFam5_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 26`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_26_check :
    evFam5_26 = evenFamRow 5 26 ∧ signedGuardCheck 160 71 302 evFam5_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 27`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_27_check :
    evFam5_27 = evenFamRow 5 27 ∧ signedGuardCheck 160 71 302 evFam5_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 28`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_28_check :
    evFam5_28 = evenFamRow 5 28 ∧ signedGuardCheck 160 71 302 evFam5_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 29`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_29_check :
    evFam5_29 = evenFamRow 5 29 ∧ signedGuardCheck 160 71 302 evFam5_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 30`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_30_check :
    evFam5_30 = evenFamRow 5 30 ∧ signedGuardCheck 160 71 302 evFam5_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 31`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_31_check :
    evFam5_31 = evenFamRow 5 31 ∧ signedGuardCheck 160 71 302 evFam5_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 32`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_32_check :
    evFam5_32 = evenFamRow 5 32 ∧ signedGuardCheck 160 71 302 evFam5_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 33`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_33_check :
    evFam5_33 = evenFamRow 5 33 ∧ signedGuardCheck 160 71 302 evFam5_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 34`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_34_check :
    evFam5_34 = evenFamRow 5 34 ∧ signedGuardCheck 160 71 302 evFam5_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 35`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_35_check :
    evFam5_35 = evenFamRow 5 35 ∧ signedGuardCheck 160 71 302 evFam5_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 36`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_36_check :
    evFam5_36 = evenFamRow 5 36 ∧ signedGuardCheck 160 71 302 evFam5_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 37`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_37_check :
    evFam5_37 = evenFamRow 5 37 ∧ signedGuardCheck 160 71 302 evFam5_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 38`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_38_check :
    evFam5_38 = evenFamRow 5 38 ∧ signedGuardCheck 160 71 302 evFam5_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 39`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_39_check :
    evFam5_39 = evenFamRow 5 39 ∧ signedGuardCheck 160 71 302 evFam5_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 40`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_40_check :
    evFam5_40 = evenFamRow 5 40 ∧ signedGuardCheck 160 71 302 evFam5_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 41`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_41_check :
    evFam5_41 = evenFamRow 5 41 ∧ signedGuardCheck 160 71 302 evFam5_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 42`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_42_check :
    evFam5_42 = evenFamRow 5 42 ∧ signedGuardCheck 160 71 302 evFam5_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 43`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_43_check :
    evFam5_43 = evenFamRow 5 43 ∧ signedGuardCheck 160 71 302 evFam5_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 44`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_44_check :
    evFam5_44 = evenFamRow 5 44 ∧ signedGuardCheck 160 71 302 evFam5_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 45`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_45_check :
    evFam5_45 = evenFamRow 5 45 ∧ signedGuardCheck 160 71 302 evFam5_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 46`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_46_check :
    evFam5_46 = evenFamRow 5 46 ∧ signedGuardCheck 160 71 302 evFam5_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 47`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_47_check :
    evFam5_47 = evenFamRow 5 47 ∧ signedGuardCheck 160 71 302 evFam5_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 48`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_48_check :
    evFam5_48 = evenFamRow 5 48 ∧ signedGuardCheck 160 71 302 evFam5_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 49`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_49_check :
    evFam5_49 = evenFamRow 5 49 ∧ signedGuardCheck 160 71 302 evFam5_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 50`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_50_check :
    evFam5_50 = evenFamRow 5 50 ∧ signedGuardCheck 160 71 302 evFam5_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 51`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_51_check :
    evFam5_51 = evenFamRow 5 51 ∧ signedGuardCheck 160 71 302 evFam5_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 52`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_52_check :
    evFam5_52 = evenFamRow 5 52 ∧ signedGuardCheck 160 71 302 evFam5_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 53`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_53_check :
    evFam5_53 = evenFamRow 5 53 ∧ signedGuardCheck 160 71 302 evFam5_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 54`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_54_check :
    evFam5_54 = evenFamRow 5 54 ∧ signedGuardCheck 160 71 302 evFam5_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 55`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_55_check :
    evFam5_55 = evenFamRow 5 55 ∧ signedGuardCheck 160 71 302 evFam5_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 56`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_56_check :
    evFam5_56 = evenFamRow 5 56 ∧ signedGuardCheck 160 71 302 evFam5_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 57`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_57_check :
    evFam5_57 = evenFamRow 5 57 ∧ signedGuardCheck 160 71 302 evFam5_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 58`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_58_check :
    evFam5_58 = evenFamRow 5 58 ∧ signedGuardCheck 160 71 302 evFam5_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 59`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_59_check :
    evFam5_59 = evenFamRow 5 59 ∧ signedGuardCheck 160 71 302 evFam5_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 60`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_60_check :
    evFam5_60 = evenFamRow 5 60 ∧ signedGuardCheck 160 71 302 evFam5_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 61`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_61_check :
    evFam5_61 = evenFamRow 5 61 ∧ signedGuardCheck 160 71 302 evFam5_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 62`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_62_check :
    evFam5_62 = evenFamRow 5 62 ∧ signedGuardCheck 160 71 302 evFam5_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 63`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_63_check :
    evFam5_63 = evenFamRow 5 63 ∧ signedGuardCheck 160 71 302 evFam5_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 64`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_64_check :
    evFam5_64 = evenFamRow 5 64 ∧ signedGuardCheck 160 71 302 evFam5_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 65`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_65_check :
    evFam5_65 = evenFamRow 5 65 ∧ signedGuardCheck 160 71 302 evFam5_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 66`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_66_check :
    evFam5_66 = evenFamRow 5 66 ∧ signedGuardCheck 160 71 302 evFam5_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 67`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_67_check :
    evFam5_67 = evenFamRow 5 67 ∧ signedGuardCheck 160 71 302 evFam5_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 68`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_68_check :
    evFam5_68 = evenFamRow 5 68 ∧ signedGuardCheck 160 71 302 evFam5_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 69`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_69_check :
    evFam5_69 = evenFamRow 5 69 ∧ signedGuardCheck 160 71 302 evFam5_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 70`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_70_check :
    evFam5_70 = evenFamRow 5 70 ∧ signedGuardCheck 160 71 302 evFam5_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 71`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_71_check :
    evFam5_71 = evenFamRow 5 71 ∧ signedGuardCheck 160 71 302 evFam5_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 72`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_72_check :
    evFam5_72 = evenFamRow 5 72 ∧ signedGuardCheck 160 71 302 evFam5_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 73`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_73_check :
    evFam5_73 = evenFamRow 5 73 ∧ signedGuardCheck 160 71 302 evFam5_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 74`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_74_check :
    evFam5_74 = evenFamRow 5 74 ∧ signedGuardCheck 160 71 302 evFam5_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
