/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family0
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 0, indices 0 to 74

Every stored row of the even family `0` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 0`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_0_check :
    evFam0_0 = evenFamRow 0 0 ∧ signedGuardCheck 160 71 302 evFam0_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 1`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_1_check :
    evFam0_1 = evenFamRow 0 1 ∧ signedGuardCheck 160 71 302 evFam0_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 2`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_2_check :
    evFam0_2 = evenFamRow 0 2 ∧ signedGuardCheck 160 71 302 evFam0_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 3`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_3_check :
    evFam0_3 = evenFamRow 0 3 ∧ signedGuardCheck 160 71 302 evFam0_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 4`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_4_check :
    evFam0_4 = evenFamRow 0 4 ∧ signedGuardCheck 160 71 302 evFam0_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 5`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_5_check :
    evFam0_5 = evenFamRow 0 5 ∧ signedGuardCheck 160 71 302 evFam0_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 6`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_6_check :
    evFam0_6 = evenFamRow 0 6 ∧ signedGuardCheck 160 71 302 evFam0_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 7`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_7_check :
    evFam0_7 = evenFamRow 0 7 ∧ signedGuardCheck 160 71 302 evFam0_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 8`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_8_check :
    evFam0_8 = evenFamRow 0 8 ∧ signedGuardCheck 160 71 302 evFam0_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 9`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_9_check :
    evFam0_9 = evenFamRow 0 9 ∧ signedGuardCheck 160 71 302 evFam0_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 10`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_10_check :
    evFam0_10 = evenFamRow 0 10 ∧ signedGuardCheck 160 71 302 evFam0_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 11`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_11_check :
    evFam0_11 = evenFamRow 0 11 ∧ signedGuardCheck 160 71 302 evFam0_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 12`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_12_check :
    evFam0_12 = evenFamRow 0 12 ∧ signedGuardCheck 160 71 302 evFam0_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 13`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_13_check :
    evFam0_13 = evenFamRow 0 13 ∧ signedGuardCheck 160 71 302 evFam0_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 14`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_14_check :
    evFam0_14 = evenFamRow 0 14 ∧ signedGuardCheck 160 71 302 evFam0_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 15`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_15_check :
    evFam0_15 = evenFamRow 0 15 ∧ signedGuardCheck 160 71 302 evFam0_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 16`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_16_check :
    evFam0_16 = evenFamRow 0 16 ∧ signedGuardCheck 160 71 302 evFam0_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 17`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_17_check :
    evFam0_17 = evenFamRow 0 17 ∧ signedGuardCheck 160 71 302 evFam0_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 18`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_18_check :
    evFam0_18 = evenFamRow 0 18 ∧ signedGuardCheck 160 71 302 evFam0_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 19`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_19_check :
    evFam0_19 = evenFamRow 0 19 ∧ signedGuardCheck 160 71 302 evFam0_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 20`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_20_check :
    evFam0_20 = evenFamRow 0 20 ∧ signedGuardCheck 160 71 302 evFam0_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 21`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_21_check :
    evFam0_21 = evenFamRow 0 21 ∧ signedGuardCheck 160 71 302 evFam0_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 22`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_22_check :
    evFam0_22 = evenFamRow 0 22 ∧ signedGuardCheck 160 71 302 evFam0_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 23`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_23_check :
    evFam0_23 = evenFamRow 0 23 ∧ signedGuardCheck 160 71 302 evFam0_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 24`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_24_check :
    evFam0_24 = evenFamRow 0 24 ∧ signedGuardCheck 160 71 302 evFam0_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 25`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_25_check :
    evFam0_25 = evenFamRow 0 25 ∧ signedGuardCheck 160 71 302 evFam0_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 26`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_26_check :
    evFam0_26 = evenFamRow 0 26 ∧ signedGuardCheck 160 71 302 evFam0_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 27`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_27_check :
    evFam0_27 = evenFamRow 0 27 ∧ signedGuardCheck 160 71 302 evFam0_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 28`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_28_check :
    evFam0_28 = evenFamRow 0 28 ∧ signedGuardCheck 160 71 302 evFam0_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 29`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_29_check :
    evFam0_29 = evenFamRow 0 29 ∧ signedGuardCheck 160 71 302 evFam0_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 30`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_30_check :
    evFam0_30 = evenFamRow 0 30 ∧ signedGuardCheck 160 71 302 evFam0_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 31`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_31_check :
    evFam0_31 = evenFamRow 0 31 ∧ signedGuardCheck 160 71 302 evFam0_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 32`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_32_check :
    evFam0_32 = evenFamRow 0 32 ∧ signedGuardCheck 160 71 302 evFam0_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 33`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_33_check :
    evFam0_33 = evenFamRow 0 33 ∧ signedGuardCheck 160 71 302 evFam0_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 34`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_34_check :
    evFam0_34 = evenFamRow 0 34 ∧ signedGuardCheck 160 71 302 evFam0_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 35`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_35_check :
    evFam0_35 = evenFamRow 0 35 ∧ signedGuardCheck 160 71 302 evFam0_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 36`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_36_check :
    evFam0_36 = evenFamRow 0 36 ∧ signedGuardCheck 160 71 302 evFam0_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 37`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_37_check :
    evFam0_37 = evenFamRow 0 37 ∧ signedGuardCheck 160 71 302 evFam0_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 38`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_38_check :
    evFam0_38 = evenFamRow 0 38 ∧ signedGuardCheck 160 71 302 evFam0_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 39`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_39_check :
    evFam0_39 = evenFamRow 0 39 ∧ signedGuardCheck 160 71 302 evFam0_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 40`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_40_check :
    evFam0_40 = evenFamRow 0 40 ∧ signedGuardCheck 160 71 302 evFam0_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 41`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_41_check :
    evFam0_41 = evenFamRow 0 41 ∧ signedGuardCheck 160 71 302 evFam0_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 42`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_42_check :
    evFam0_42 = evenFamRow 0 42 ∧ signedGuardCheck 160 71 302 evFam0_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 43`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_43_check :
    evFam0_43 = evenFamRow 0 43 ∧ signedGuardCheck 160 71 302 evFam0_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 44`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_44_check :
    evFam0_44 = evenFamRow 0 44 ∧ signedGuardCheck 160 71 302 evFam0_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 45`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_45_check :
    evFam0_45 = evenFamRow 0 45 ∧ signedGuardCheck 160 71 302 evFam0_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 46`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_46_check :
    evFam0_46 = evenFamRow 0 46 ∧ signedGuardCheck 160 71 302 evFam0_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 47`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_47_check :
    evFam0_47 = evenFamRow 0 47 ∧ signedGuardCheck 160 71 302 evFam0_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 48`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_48_check :
    evFam0_48 = evenFamRow 0 48 ∧ signedGuardCheck 160 71 302 evFam0_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 49`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_49_check :
    evFam0_49 = evenFamRow 0 49 ∧ signedGuardCheck 160 71 302 evFam0_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 50`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_50_check :
    evFam0_50 = evenFamRow 0 50 ∧ signedGuardCheck 160 71 302 evFam0_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 51`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_51_check :
    evFam0_51 = evenFamRow 0 51 ∧ signedGuardCheck 160 71 302 evFam0_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 52`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_52_check :
    evFam0_52 = evenFamRow 0 52 ∧ signedGuardCheck 160 71 302 evFam0_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 53`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_53_check :
    evFam0_53 = evenFamRow 0 53 ∧ signedGuardCheck 160 71 302 evFam0_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 54`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_54_check :
    evFam0_54 = evenFamRow 0 54 ∧ signedGuardCheck 160 71 302 evFam0_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 55`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_55_check :
    evFam0_55 = evenFamRow 0 55 ∧ signedGuardCheck 160 71 302 evFam0_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 56`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_56_check :
    evFam0_56 = evenFamRow 0 56 ∧ signedGuardCheck 160 71 302 evFam0_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 57`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_57_check :
    evFam0_57 = evenFamRow 0 57 ∧ signedGuardCheck 160 71 302 evFam0_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 58`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_58_check :
    evFam0_58 = evenFamRow 0 58 ∧ signedGuardCheck 160 71 302 evFam0_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 59`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_59_check :
    evFam0_59 = evenFamRow 0 59 ∧ signedGuardCheck 160 71 302 evFam0_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 60`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_60_check :
    evFam0_60 = evenFamRow 0 60 ∧ signedGuardCheck 160 71 302 evFam0_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 61`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_61_check :
    evFam0_61 = evenFamRow 0 61 ∧ signedGuardCheck 160 71 302 evFam0_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 62`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_62_check :
    evFam0_62 = evenFamRow 0 62 ∧ signedGuardCheck 160 71 302 evFam0_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 63`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_63_check :
    evFam0_63 = evenFamRow 0 63 ∧ signedGuardCheck 160 71 302 evFam0_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 64`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_64_check :
    evFam0_64 = evenFamRow 0 64 ∧ signedGuardCheck 160 71 302 evFam0_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 65`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_65_check :
    evFam0_65 = evenFamRow 0 65 ∧ signedGuardCheck 160 71 302 evFam0_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 66`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_66_check :
    evFam0_66 = evenFamRow 0 66 ∧ signedGuardCheck 160 71 302 evFam0_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 67`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_67_check :
    evFam0_67 = evenFamRow 0 67 ∧ signedGuardCheck 160 71 302 evFam0_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 68`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_68_check :
    evFam0_68 = evenFamRow 0 68 ∧ signedGuardCheck 160 71 302 evFam0_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 69`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_69_check :
    evFam0_69 = evenFamRow 0 69 ∧ signedGuardCheck 160 71 302 evFam0_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 70`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_70_check :
    evFam0_70 = evenFamRow 0 70 ∧ signedGuardCheck 160 71 302 evFam0_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 71`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_71_check :
    evFam0_71 = evenFamRow 0 71 ∧ signedGuardCheck 160 71 302 evFam0_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 72`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_72_check :
    evFam0_72 = evenFamRow 0 72 ∧ signedGuardCheck 160 71 302 evFam0_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 73`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_73_check :
    evFam0_73 = evenFamRow 0 73 ∧ signedGuardCheck 160 71 302 evFam0_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 74`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_74_check :
    evFam0_74 = evenFamRow 0 74 ∧ signedGuardCheck 160 71 302 evFam0_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
