/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family3
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 3, indices 0 to 74

Every stored row of the even family `3` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `3` (the pressure rows) agrees with `evenFamRow 3 0`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_0_check :
    evFam3_0 = evenFamRow 3 0 ∧ signedGuardCheck 160 71 302 evFam3_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `3` (the pressure rows) agrees with `evenFamRow 3 1`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_1_check :
    evFam3_1 = evenFamRow 3 1 ∧ signedGuardCheck 160 71 302 evFam3_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `3` (the pressure rows) agrees with `evenFamRow 3 2`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_2_check :
    evFam3_2 = evenFamRow 3 2 ∧ signedGuardCheck 160 71 302 evFam3_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `3` (the pressure rows) agrees with `evenFamRow 3 3`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_3_check :
    evFam3_3 = evenFamRow 3 3 ∧ signedGuardCheck 160 71 302 evFam3_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `3` (the pressure rows) agrees with `evenFamRow 3 4`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_4_check :
    evFam3_4 = evenFamRow 3 4 ∧ signedGuardCheck 160 71 302 evFam3_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `3` (the pressure rows) agrees with `evenFamRow 3 5`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_5_check :
    evFam3_5 = evenFamRow 3 5 ∧ signedGuardCheck 160 71 302 evFam3_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `3` (the pressure rows) agrees with `evenFamRow 3 6`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_6_check :
    evFam3_6 = evenFamRow 3 6 ∧ signedGuardCheck 160 71 302 evFam3_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `3` (the pressure rows) agrees with `evenFamRow 3 7`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_7_check :
    evFam3_7 = evenFamRow 3 7 ∧ signedGuardCheck 160 71 302 evFam3_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `3` (the pressure rows) agrees with `evenFamRow 3 8`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_8_check :
    evFam3_8 = evenFamRow 3 8 ∧ signedGuardCheck 160 71 302 evFam3_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `3` (the pressure rows) agrees with `evenFamRow 3 9`; its
302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_9_check :
    evFam3_9 = evenFamRow 3 9 ∧ signedGuardCheck 160 71 302 evFam3_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `3` (the pressure rows) agrees with `evenFamRow 3 10`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_10_check :
    evFam3_10 = evenFamRow 3 10 ∧ signedGuardCheck 160 71 302 evFam3_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `3` (the pressure rows) agrees with `evenFamRow 3 11`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_11_check :
    evFam3_11 = evenFamRow 3 11 ∧ signedGuardCheck 160 71 302 evFam3_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `3` (the pressure rows) agrees with `evenFamRow 3 12`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_12_check :
    evFam3_12 = evenFamRow 3 12 ∧ signedGuardCheck 160 71 302 evFam3_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `3` (the pressure rows) agrees with `evenFamRow 3 13`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_13_check :
    evFam3_13 = evenFamRow 3 13 ∧ signedGuardCheck 160 71 302 evFam3_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `3` (the pressure rows) agrees with `evenFamRow 3 14`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_14_check :
    evFam3_14 = evenFamRow 3 14 ∧ signedGuardCheck 160 71 302 evFam3_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `3` (the pressure rows) agrees with `evenFamRow 3 15`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_15_check :
    evFam3_15 = evenFamRow 3 15 ∧ signedGuardCheck 160 71 302 evFam3_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `3` (the pressure rows) agrees with `evenFamRow 3 16`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_16_check :
    evFam3_16 = evenFamRow 3 16 ∧ signedGuardCheck 160 71 302 evFam3_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `3` (the pressure rows) agrees with `evenFamRow 3 17`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_17_check :
    evFam3_17 = evenFamRow 3 17 ∧ signedGuardCheck 160 71 302 evFam3_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `3` (the pressure rows) agrees with `evenFamRow 3 18`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_18_check :
    evFam3_18 = evenFamRow 3 18 ∧ signedGuardCheck 160 71 302 evFam3_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `3` (the pressure rows) agrees with `evenFamRow 3 19`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_19_check :
    evFam3_19 = evenFamRow 3 19 ∧ signedGuardCheck 160 71 302 evFam3_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `3` (the pressure rows) agrees with `evenFamRow 3 20`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_20_check :
    evFam3_20 = evenFamRow 3 20 ∧ signedGuardCheck 160 71 302 evFam3_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `3` (the pressure rows) agrees with `evenFamRow 3 21`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_21_check :
    evFam3_21 = evenFamRow 3 21 ∧ signedGuardCheck 160 71 302 evFam3_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `3` (the pressure rows) agrees with `evenFamRow 3 22`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_22_check :
    evFam3_22 = evenFamRow 3 22 ∧ signedGuardCheck 160 71 302 evFam3_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `3` (the pressure rows) agrees with `evenFamRow 3 23`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_23_check :
    evFam3_23 = evenFamRow 3 23 ∧ signedGuardCheck 160 71 302 evFam3_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `3` (the pressure rows) agrees with `evenFamRow 3 24`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_24_check :
    evFam3_24 = evenFamRow 3 24 ∧ signedGuardCheck 160 71 302 evFam3_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `3` (the pressure rows) agrees with `evenFamRow 3 25`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_25_check :
    evFam3_25 = evenFamRow 3 25 ∧ signedGuardCheck 160 71 302 evFam3_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `3` (the pressure rows) agrees with `evenFamRow 3 26`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_26_check :
    evFam3_26 = evenFamRow 3 26 ∧ signedGuardCheck 160 71 302 evFam3_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `3` (the pressure rows) agrees with `evenFamRow 3 27`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_27_check :
    evFam3_27 = evenFamRow 3 27 ∧ signedGuardCheck 160 71 302 evFam3_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `3` (the pressure rows) agrees with `evenFamRow 3 28`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_28_check :
    evFam3_28 = evenFamRow 3 28 ∧ signedGuardCheck 160 71 302 evFam3_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `3` (the pressure rows) agrees with `evenFamRow 3 29`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_29_check :
    evFam3_29 = evenFamRow 3 29 ∧ signedGuardCheck 160 71 302 evFam3_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `3` (the pressure rows) agrees with `evenFamRow 3 30`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_30_check :
    evFam3_30 = evenFamRow 3 30 ∧ signedGuardCheck 160 71 302 evFam3_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `3` (the pressure rows) agrees with `evenFamRow 3 31`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_31_check :
    evFam3_31 = evenFamRow 3 31 ∧ signedGuardCheck 160 71 302 evFam3_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `3` (the pressure rows) agrees with `evenFamRow 3 32`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_32_check :
    evFam3_32 = evenFamRow 3 32 ∧ signedGuardCheck 160 71 302 evFam3_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `3` (the pressure rows) agrees with `evenFamRow 3 33`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_33_check :
    evFam3_33 = evenFamRow 3 33 ∧ signedGuardCheck 160 71 302 evFam3_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `3` (the pressure rows) agrees with `evenFamRow 3 34`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_34_check :
    evFam3_34 = evenFamRow 3 34 ∧ signedGuardCheck 160 71 302 evFam3_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `3` (the pressure rows) agrees with `evenFamRow 3 35`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_35_check :
    evFam3_35 = evenFamRow 3 35 ∧ signedGuardCheck 160 71 302 evFam3_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `3` (the pressure rows) agrees with `evenFamRow 3 36`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_36_check :
    evFam3_36 = evenFamRow 3 36 ∧ signedGuardCheck 160 71 302 evFam3_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `3` (the pressure rows) agrees with `evenFamRow 3 37`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_37_check :
    evFam3_37 = evenFamRow 3 37 ∧ signedGuardCheck 160 71 302 evFam3_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `3` (the pressure rows) agrees with `evenFamRow 3 38`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_38_check :
    evFam3_38 = evenFamRow 3 38 ∧ signedGuardCheck 160 71 302 evFam3_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `3` (the pressure rows) agrees with `evenFamRow 3 39`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_39_check :
    evFam3_39 = evenFamRow 3 39 ∧ signedGuardCheck 160 71 302 evFam3_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `3` (the pressure rows) agrees with `evenFamRow 3 40`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_40_check :
    evFam3_40 = evenFamRow 3 40 ∧ signedGuardCheck 160 71 302 evFam3_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `3` (the pressure rows) agrees with `evenFamRow 3 41`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_41_check :
    evFam3_41 = evenFamRow 3 41 ∧ signedGuardCheck 160 71 302 evFam3_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `3` (the pressure rows) agrees with `evenFamRow 3 42`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_42_check :
    evFam3_42 = evenFamRow 3 42 ∧ signedGuardCheck 160 71 302 evFam3_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `3` (the pressure rows) agrees with `evenFamRow 3 43`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_43_check :
    evFam3_43 = evenFamRow 3 43 ∧ signedGuardCheck 160 71 302 evFam3_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `3` (the pressure rows) agrees with `evenFamRow 3 44`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_44_check :
    evFam3_44 = evenFamRow 3 44 ∧ signedGuardCheck 160 71 302 evFam3_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `3` (the pressure rows) agrees with `evenFamRow 3 45`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_45_check :
    evFam3_45 = evenFamRow 3 45 ∧ signedGuardCheck 160 71 302 evFam3_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `3` (the pressure rows) agrees with `evenFamRow 3 46`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_46_check :
    evFam3_46 = evenFamRow 3 46 ∧ signedGuardCheck 160 71 302 evFam3_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `3` (the pressure rows) agrees with `evenFamRow 3 47`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_47_check :
    evFam3_47 = evenFamRow 3 47 ∧ signedGuardCheck 160 71 302 evFam3_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `3` (the pressure rows) agrees with `evenFamRow 3 48`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_48_check :
    evFam3_48 = evenFamRow 3 48 ∧ signedGuardCheck 160 71 302 evFam3_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `3` (the pressure rows) agrees with `evenFamRow 3 49`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_49_check :
    evFam3_49 = evenFamRow 3 49 ∧ signedGuardCheck 160 71 302 evFam3_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `3` (the pressure rows) agrees with `evenFamRow 3 50`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_50_check :
    evFam3_50 = evenFamRow 3 50 ∧ signedGuardCheck 160 71 302 evFam3_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `3` (the pressure rows) agrees with `evenFamRow 3 51`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_51_check :
    evFam3_51 = evenFamRow 3 51 ∧ signedGuardCheck 160 71 302 evFam3_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `3` (the pressure rows) agrees with `evenFamRow 3 52`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_52_check :
    evFam3_52 = evenFamRow 3 52 ∧ signedGuardCheck 160 71 302 evFam3_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `3` (the pressure rows) agrees with `evenFamRow 3 53`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_53_check :
    evFam3_53 = evenFamRow 3 53 ∧ signedGuardCheck 160 71 302 evFam3_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `3` (the pressure rows) agrees with `evenFamRow 3 54`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_54_check :
    evFam3_54 = evenFamRow 3 54 ∧ signedGuardCheck 160 71 302 evFam3_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `3` (the pressure rows) agrees with `evenFamRow 3 55`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_55_check :
    evFam3_55 = evenFamRow 3 55 ∧ signedGuardCheck 160 71 302 evFam3_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `3` (the pressure rows) agrees with `evenFamRow 3 56`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_56_check :
    evFam3_56 = evenFamRow 3 56 ∧ signedGuardCheck 160 71 302 evFam3_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `3` (the pressure rows) agrees with `evenFamRow 3 57`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_57_check :
    evFam3_57 = evenFamRow 3 57 ∧ signedGuardCheck 160 71 302 evFam3_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `3` (the pressure rows) agrees with `evenFamRow 3 58`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_58_check :
    evFam3_58 = evenFamRow 3 58 ∧ signedGuardCheck 160 71 302 evFam3_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `3` (the pressure rows) agrees with `evenFamRow 3 59`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_59_check :
    evFam3_59 = evenFamRow 3 59 ∧ signedGuardCheck 160 71 302 evFam3_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `3` (the pressure rows) agrees with `evenFamRow 3 60`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_60_check :
    evFam3_60 = evenFamRow 3 60 ∧ signedGuardCheck 160 71 302 evFam3_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `3` (the pressure rows) agrees with `evenFamRow 3 61`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_61_check :
    evFam3_61 = evenFamRow 3 61 ∧ signedGuardCheck 160 71 302 evFam3_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `3` (the pressure rows) agrees with `evenFamRow 3 62`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_62_check :
    evFam3_62 = evenFamRow 3 62 ∧ signedGuardCheck 160 71 302 evFam3_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `3` (the pressure rows) agrees with `evenFamRow 3 63`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_63_check :
    evFam3_63 = evenFamRow 3 63 ∧ signedGuardCheck 160 71 302 evFam3_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `3` (the pressure rows) agrees with `evenFamRow 3 64`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_64_check :
    evFam3_64 = evenFamRow 3 64 ∧ signedGuardCheck 160 71 302 evFam3_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `3` (the pressure rows) agrees with `evenFamRow 3 65`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_65_check :
    evFam3_65 = evenFamRow 3 65 ∧ signedGuardCheck 160 71 302 evFam3_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `3` (the pressure rows) agrees with `evenFamRow 3 66`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_66_check :
    evFam3_66 = evenFamRow 3 66 ∧ signedGuardCheck 160 71 302 evFam3_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `3` (the pressure rows) agrees with `evenFamRow 3 67`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_67_check :
    evFam3_67 = evenFamRow 3 67 ∧ signedGuardCheck 160 71 302 evFam3_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `3` (the pressure rows) agrees with `evenFamRow 3 68`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_68_check :
    evFam3_68 = evenFamRow 3 68 ∧ signedGuardCheck 160 71 302 evFam3_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `3` (the pressure rows) agrees with `evenFamRow 3 69`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_69_check :
    evFam3_69 = evenFamRow 3 69 ∧ signedGuardCheck 160 71 302 evFam3_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `3` (the pressure rows) agrees with `evenFamRow 3 70`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_70_check :
    evFam3_70 = evenFamRow 3 70 ∧ signedGuardCheck 160 71 302 evFam3_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `3` (the pressure rows) agrees with `evenFamRow 3 71`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_71_check :
    evFam3_71 = evenFamRow 3 71 ∧ signedGuardCheck 160 71 302 evFam3_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `3` (the pressure rows) agrees with `evenFamRow 3 72`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_72_check :
    evFam3_72 = evenFamRow 3 72 ∧ signedGuardCheck 160 71 302 evFam3_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `3` (the pressure rows) agrees with `evenFamRow 3 73`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_73_check :
    evFam3_73 = evenFamRow 3 73 ∧ signedGuardCheck 160 71 302 evFam3_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `3` (the pressure rows) agrees with `evenFamRow 3 74`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_74_check :
    evFam3_74 = evenFamRow 3 74 ∧ signedGuardCheck 160 71 302 evFam3_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
