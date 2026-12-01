/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family1
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 1, indices 0 to 74

Every stored row of the even family `1` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 0`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_0_check :
    evFam1_0 = evenFamRow 1 0 ∧ signedGuardCheck 160 71 302 evFam1_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 1`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_1_check :
    evFam1_1 = evenFamRow 1 1 ∧ signedGuardCheck 160 71 302 evFam1_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 2`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_2_check :
    evFam1_2 = evenFamRow 1 2 ∧ signedGuardCheck 160 71 302 evFam1_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 3`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_3_check :
    evFam1_3 = evenFamRow 1 3 ∧ signedGuardCheck 160 71 302 evFam1_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 4`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_4_check :
    evFam1_4 = evenFamRow 1 4 ∧ signedGuardCheck 160 71 302 evFam1_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 5`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_5_check :
    evFam1_5 = evenFamRow 1 5 ∧ signedGuardCheck 160 71 302 evFam1_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 6`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_6_check :
    evFam1_6 = evenFamRow 1 6 ∧ signedGuardCheck 160 71 302 evFam1_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 7`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_7_check :
    evFam1_7 = evenFamRow 1 7 ∧ signedGuardCheck 160 71 302 evFam1_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 8`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_8_check :
    evFam1_8 = evenFamRow 1 8 ∧ signedGuardCheck 160 71 302 evFam1_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 9`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_9_check :
    evFam1_9 = evenFamRow 1 9 ∧ signedGuardCheck 160 71 302 evFam1_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 10`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_10_check :
    evFam1_10 = evenFamRow 1 10 ∧ signedGuardCheck 160 71 302 evFam1_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 11`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_11_check :
    evFam1_11 = evenFamRow 1 11 ∧ signedGuardCheck 160 71 302 evFam1_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 12`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_12_check :
    evFam1_12 = evenFamRow 1 12 ∧ signedGuardCheck 160 71 302 evFam1_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 13`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_13_check :
    evFam1_13 = evenFamRow 1 13 ∧ signedGuardCheck 160 71 302 evFam1_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 14`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_14_check :
    evFam1_14 = evenFamRow 1 14 ∧ signedGuardCheck 160 71 302 evFam1_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 15`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_15_check :
    evFam1_15 = evenFamRow 1 15 ∧ signedGuardCheck 160 71 302 evFam1_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 16`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_16_check :
    evFam1_16 = evenFamRow 1 16 ∧ signedGuardCheck 160 71 302 evFam1_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 17`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_17_check :
    evFam1_17 = evenFamRow 1 17 ∧ signedGuardCheck 160 71 302 evFam1_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 18`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_18_check :
    evFam1_18 = evenFamRow 1 18 ∧ signedGuardCheck 160 71 302 evFam1_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 19`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_19_check :
    evFam1_19 = evenFamRow 1 19 ∧ signedGuardCheck 160 71 302 evFam1_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 20`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_20_check :
    evFam1_20 = evenFamRow 1 20 ∧ signedGuardCheck 160 71 302 evFam1_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 21`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_21_check :
    evFam1_21 = evenFamRow 1 21 ∧ signedGuardCheck 160 71 302 evFam1_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 22`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_22_check :
    evFam1_22 = evenFamRow 1 22 ∧ signedGuardCheck 160 71 302 evFam1_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 23`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_23_check :
    evFam1_23 = evenFamRow 1 23 ∧ signedGuardCheck 160 71 302 evFam1_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 24`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_24_check :
    evFam1_24 = evenFamRow 1 24 ∧ signedGuardCheck 160 71 302 evFam1_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 25`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_25_check :
    evFam1_25 = evenFamRow 1 25 ∧ signedGuardCheck 160 71 302 evFam1_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 26`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_26_check :
    evFam1_26 = evenFamRow 1 26 ∧ signedGuardCheck 160 71 302 evFam1_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 27`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_27_check :
    evFam1_27 = evenFamRow 1 27 ∧ signedGuardCheck 160 71 302 evFam1_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 28`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_28_check :
    evFam1_28 = evenFamRow 1 28 ∧ signedGuardCheck 160 71 302 evFam1_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 29`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_29_check :
    evFam1_29 = evenFamRow 1 29 ∧ signedGuardCheck 160 71 302 evFam1_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 30`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_30_check :
    evFam1_30 = evenFamRow 1 30 ∧ signedGuardCheck 160 71 302 evFam1_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 31`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_31_check :
    evFam1_31 = evenFamRow 1 31 ∧ signedGuardCheck 160 71 302 evFam1_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 32`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_32_check :
    evFam1_32 = evenFamRow 1 32 ∧ signedGuardCheck 160 71 302 evFam1_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 33`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_33_check :
    evFam1_33 = evenFamRow 1 33 ∧ signedGuardCheck 160 71 302 evFam1_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 34`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_34_check :
    evFam1_34 = evenFamRow 1 34 ∧ signedGuardCheck 160 71 302 evFam1_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 35`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_35_check :
    evFam1_35 = evenFamRow 1 35 ∧ signedGuardCheck 160 71 302 evFam1_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 36`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_36_check :
    evFam1_36 = evenFamRow 1 36 ∧ signedGuardCheck 160 71 302 evFam1_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 37`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_37_check :
    evFam1_37 = evenFamRow 1 37 ∧ signedGuardCheck 160 71 302 evFam1_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 38`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_38_check :
    evFam1_38 = evenFamRow 1 38 ∧ signedGuardCheck 160 71 302 evFam1_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 39`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_39_check :
    evFam1_39 = evenFamRow 1 39 ∧ signedGuardCheck 160 71 302 evFam1_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 40`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_40_check :
    evFam1_40 = evenFamRow 1 40 ∧ signedGuardCheck 160 71 302 evFam1_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 41`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_41_check :
    evFam1_41 = evenFamRow 1 41 ∧ signedGuardCheck 160 71 302 evFam1_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 42`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_42_check :
    evFam1_42 = evenFamRow 1 42 ∧ signedGuardCheck 160 71 302 evFam1_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 43`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_43_check :
    evFam1_43 = evenFamRow 1 43 ∧ signedGuardCheck 160 71 302 evFam1_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 44`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_44_check :
    evFam1_44 = evenFamRow 1 44 ∧ signedGuardCheck 160 71 302 evFam1_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 45`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_45_check :
    evFam1_45 = evenFamRow 1 45 ∧ signedGuardCheck 160 71 302 evFam1_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 46`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_46_check :
    evFam1_46 = evenFamRow 1 46 ∧ signedGuardCheck 160 71 302 evFam1_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 47`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_47_check :
    evFam1_47 = evenFamRow 1 47 ∧ signedGuardCheck 160 71 302 evFam1_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 48`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_48_check :
    evFam1_48 = evenFamRow 1 48 ∧ signedGuardCheck 160 71 302 evFam1_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 49`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_49_check :
    evFam1_49 = evenFamRow 1 49 ∧ signedGuardCheck 160 71 302 evFam1_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 50`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_50_check :
    evFam1_50 = evenFamRow 1 50 ∧ signedGuardCheck 160 71 302 evFam1_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 51`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_51_check :
    evFam1_51 = evenFamRow 1 51 ∧ signedGuardCheck 160 71 302 evFam1_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 52`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_52_check :
    evFam1_52 = evenFamRow 1 52 ∧ signedGuardCheck 160 71 302 evFam1_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 53`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_53_check :
    evFam1_53 = evenFamRow 1 53 ∧ signedGuardCheck 160 71 302 evFam1_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 54`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_54_check :
    evFam1_54 = evenFamRow 1 54 ∧ signedGuardCheck 160 71 302 evFam1_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 55`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_55_check :
    evFam1_55 = evenFamRow 1 55 ∧ signedGuardCheck 160 71 302 evFam1_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 56`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_56_check :
    evFam1_56 = evenFamRow 1 56 ∧ signedGuardCheck 160 71 302 evFam1_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 57`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_57_check :
    evFam1_57 = evenFamRow 1 57 ∧ signedGuardCheck 160 71 302 evFam1_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 58`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_58_check :
    evFam1_58 = evenFamRow 1 58 ∧ signedGuardCheck 160 71 302 evFam1_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 59`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_59_check :
    evFam1_59 = evenFamRow 1 59 ∧ signedGuardCheck 160 71 302 evFam1_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 60`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_60_check :
    evFam1_60 = evenFamRow 1 60 ∧ signedGuardCheck 160 71 302 evFam1_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 61`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_61_check :
    evFam1_61 = evenFamRow 1 61 ∧ signedGuardCheck 160 71 302 evFam1_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 62`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_62_check :
    evFam1_62 = evenFamRow 1 62 ∧ signedGuardCheck 160 71 302 evFam1_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 63`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_63_check :
    evFam1_63 = evenFamRow 1 63 ∧ signedGuardCheck 160 71 302 evFam1_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 64`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_64_check :
    evFam1_64 = evenFamRow 1 64 ∧ signedGuardCheck 160 71 302 evFam1_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 65`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_65_check :
    evFam1_65 = evenFamRow 1 65 ∧ signedGuardCheck 160 71 302 evFam1_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 66`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_66_check :
    evFam1_66 = evenFamRow 1 66 ∧ signedGuardCheck 160 71 302 evFam1_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 67`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_67_check :
    evFam1_67 = evenFamRow 1 67 ∧ signedGuardCheck 160 71 302 evFam1_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 68`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_68_check :
    evFam1_68 = evenFamRow 1 68 ∧ signedGuardCheck 160 71 302 evFam1_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 69`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_69_check :
    evFam1_69 = evenFamRow 1 69 ∧ signedGuardCheck 160 71 302 evFam1_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 70`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_70_check :
    evFam1_70 = evenFamRow 1 70 ∧ signedGuardCheck 160 71 302 evFam1_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 71`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_71_check :
    evFam1_71 = evenFamRow 1 71 ∧ signedGuardCheck 160 71 302 evFam1_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 72`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_72_check :
    evFam1_72 = evenFamRow 1 72 ∧ signedGuardCheck 160 71 302 evFam1_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 73`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_73_check :
    evFam1_73 = evenFamRow 1 73 ∧ signedGuardCheck 160 71 302 evFam1_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 74`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_74_check :
    evFam1_74 = evenFamRow 1 74 ∧ signedGuardCheck 160 71 302 evFam1_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
