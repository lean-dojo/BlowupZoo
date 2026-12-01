/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family2
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 2, indices 0 to 74

Every stored row of the even family `2` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `0` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 0`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_0_check :
    evFam2_0 = evenFamRow 2 0 ∧ signedGuardCheck 160 71 301 evFam2_0 = true := by
  decide +kernel

/-- Stored angular row `1` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 1`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_1_check :
    evFam2_1 = evenFamRow 2 1 ∧ signedGuardCheck 160 71 301 evFam2_1 = true := by
  decide +kernel

/-- Stored angular row `2` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 2`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_2_check :
    evFam2_2 = evenFamRow 2 2 ∧ signedGuardCheck 160 71 301 evFam2_2 = true := by
  decide +kernel

/-- Stored angular row `3` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 3`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_3_check :
    evFam2_3 = evenFamRow 2 3 ∧ signedGuardCheck 160 71 301 evFam2_3 = true := by
  decide +kernel

/-- Stored angular row `4` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 4`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_4_check :
    evFam2_4 = evenFamRow 2 4 ∧ signedGuardCheck 160 71 301 evFam2_4 = true := by
  decide +kernel

/-- Stored angular row `5` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 5`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_5_check :
    evFam2_5 = evenFamRow 2 5 ∧ signedGuardCheck 160 71 301 evFam2_5 = true := by
  decide +kernel

/-- Stored angular row `6` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 6`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_6_check :
    evFam2_6 = evenFamRow 2 6 ∧ signedGuardCheck 160 71 301 evFam2_6 = true := by
  decide +kernel

/-- Stored angular row `7` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 7`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_7_check :
    evFam2_7 = evenFamRow 2 7 ∧ signedGuardCheck 160 71 301 evFam2_7 = true := by
  decide +kernel

/-- Stored angular row `8` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 8`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_8_check :
    evFam2_8 = evenFamRow 2 8 ∧ signedGuardCheck 160 71 301 evFam2_8 = true := by
  decide +kernel

/-- Stored angular row `9` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 9`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_9_check :
    evFam2_9 = evenFamRow 2 9 ∧ signedGuardCheck 160 71 301 evFam2_9 = true := by
  decide +kernel

/-- Stored angular row `10` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 10`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_10_check :
    evFam2_10 = evenFamRow 2 10 ∧ signedGuardCheck 160 71 301 evFam2_10 = true := by
  decide +kernel

/-- Stored angular row `11` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 11`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_11_check :
    evFam2_11 = evenFamRow 2 11 ∧ signedGuardCheck 160 71 301 evFam2_11 = true := by
  decide +kernel

/-- Stored angular row `12` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 12`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_12_check :
    evFam2_12 = evenFamRow 2 12 ∧ signedGuardCheck 160 71 301 evFam2_12 = true := by
  decide +kernel

/-- Stored angular row `13` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 13`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_13_check :
    evFam2_13 = evenFamRow 2 13 ∧ signedGuardCheck 160 71 301 evFam2_13 = true := by
  decide +kernel

/-- Stored angular row `14` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 14`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_14_check :
    evFam2_14 = evenFamRow 2 14 ∧ signedGuardCheck 160 71 301 evFam2_14 = true := by
  decide +kernel

/-- Stored angular row `15` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 15`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_15_check :
    evFam2_15 = evenFamRow 2 15 ∧ signedGuardCheck 160 71 301 evFam2_15 = true := by
  decide +kernel

/-- Stored angular row `16` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 16`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_16_check :
    evFam2_16 = evenFamRow 2 16 ∧ signedGuardCheck 160 71 301 evFam2_16 = true := by
  decide +kernel

/-- Stored angular row `17` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 17`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_17_check :
    evFam2_17 = evenFamRow 2 17 ∧ signedGuardCheck 160 71 301 evFam2_17 = true := by
  decide +kernel

/-- Stored angular row `18` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 18`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_18_check :
    evFam2_18 = evenFamRow 2 18 ∧ signedGuardCheck 160 71 301 evFam2_18 = true := by
  decide +kernel

/-- Stored angular row `19` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 19`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_19_check :
    evFam2_19 = evenFamRow 2 19 ∧ signedGuardCheck 160 71 301 evFam2_19 = true := by
  decide +kernel

/-- Stored angular row `20` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 20`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_20_check :
    evFam2_20 = evenFamRow 2 20 ∧ signedGuardCheck 160 71 301 evFam2_20 = true := by
  decide +kernel

/-- Stored angular row `21` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 21`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_21_check :
    evFam2_21 = evenFamRow 2 21 ∧ signedGuardCheck 160 71 301 evFam2_21 = true := by
  decide +kernel

/-- Stored angular row `22` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 22`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_22_check :
    evFam2_22 = evenFamRow 2 22 ∧ signedGuardCheck 160 71 301 evFam2_22 = true := by
  decide +kernel

/-- Stored angular row `23` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 23`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_23_check :
    evFam2_23 = evenFamRow 2 23 ∧ signedGuardCheck 160 71 301 evFam2_23 = true := by
  decide +kernel

/-- Stored angular row `24` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 24`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_24_check :
    evFam2_24 = evenFamRow 2 24 ∧ signedGuardCheck 160 71 301 evFam2_24 = true := by
  decide +kernel

/-- Stored angular row `25` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 25`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_25_check :
    evFam2_25 = evenFamRow 2 25 ∧ signedGuardCheck 160 71 301 evFam2_25 = true := by
  decide +kernel

/-- Stored angular row `26` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 26`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_26_check :
    evFam2_26 = evenFamRow 2 26 ∧ signedGuardCheck 160 71 301 evFam2_26 = true := by
  decide +kernel

/-- Stored angular row `27` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 27`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_27_check :
    evFam2_27 = evenFamRow 2 27 ∧ signedGuardCheck 160 71 301 evFam2_27 = true := by
  decide +kernel

/-- Stored angular row `28` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 28`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_28_check :
    evFam2_28 = evenFamRow 2 28 ∧ signedGuardCheck 160 71 301 evFam2_28 = true := by
  decide +kernel

/-- Stored angular row `29` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 29`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_29_check :
    evFam2_29 = evenFamRow 2 29 ∧ signedGuardCheck 160 71 301 evFam2_29 = true := by
  decide +kernel

/-- Stored angular row `30` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 30`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_30_check :
    evFam2_30 = evenFamRow 2 30 ∧ signedGuardCheck 160 71 301 evFam2_30 = true := by
  decide +kernel

/-- Stored angular row `31` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 31`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_31_check :
    evFam2_31 = evenFamRow 2 31 ∧ signedGuardCheck 160 71 301 evFam2_31 = true := by
  decide +kernel

/-- Stored angular row `32` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 32`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_32_check :
    evFam2_32 = evenFamRow 2 32 ∧ signedGuardCheck 160 71 301 evFam2_32 = true := by
  decide +kernel

/-- Stored angular row `33` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 33`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_33_check :
    evFam2_33 = evenFamRow 2 33 ∧ signedGuardCheck 160 71 301 evFam2_33 = true := by
  decide +kernel

/-- Stored angular row `34` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 34`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_34_check :
    evFam2_34 = evenFamRow 2 34 ∧ signedGuardCheck 160 71 301 evFam2_34 = true := by
  decide +kernel

/-- Stored angular row `35` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 35`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_35_check :
    evFam2_35 = evenFamRow 2 35 ∧ signedGuardCheck 160 71 301 evFam2_35 = true := by
  decide +kernel

/-- Stored angular row `36` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 36`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_36_check :
    evFam2_36 = evenFamRow 2 36 ∧ signedGuardCheck 160 71 301 evFam2_36 = true := by
  decide +kernel

/-- Stored angular row `37` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 37`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_37_check :
    evFam2_37 = evenFamRow 2 37 ∧ signedGuardCheck 160 71 301 evFam2_37 = true := by
  decide +kernel

/-- Stored angular row `38` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 38`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_38_check :
    evFam2_38 = evenFamRow 2 38 ∧ signedGuardCheck 160 71 301 evFam2_38 = true := by
  decide +kernel

/-- Stored angular row `39` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 39`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_39_check :
    evFam2_39 = evenFamRow 2 39 ∧ signedGuardCheck 160 71 301 evFam2_39 = true := by
  decide +kernel

/-- Stored angular row `40` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 40`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_40_check :
    evFam2_40 = evenFamRow 2 40 ∧ signedGuardCheck 160 71 301 evFam2_40 = true := by
  decide +kernel

/-- Stored angular row `41` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 41`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_41_check :
    evFam2_41 = evenFamRow 2 41 ∧ signedGuardCheck 160 71 301 evFam2_41 = true := by
  decide +kernel

/-- Stored angular row `42` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 42`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_42_check :
    evFam2_42 = evenFamRow 2 42 ∧ signedGuardCheck 160 71 301 evFam2_42 = true := by
  decide +kernel

/-- Stored angular row `43` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 43`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_43_check :
    evFam2_43 = evenFamRow 2 43 ∧ signedGuardCheck 160 71 301 evFam2_43 = true := by
  decide +kernel

/-- Stored angular row `44` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 44`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_44_check :
    evFam2_44 = evenFamRow 2 44 ∧ signedGuardCheck 160 71 301 evFam2_44 = true := by
  decide +kernel

/-- Stored angular row `45` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 45`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_45_check :
    evFam2_45 = evenFamRow 2 45 ∧ signedGuardCheck 160 71 301 evFam2_45 = true := by
  decide +kernel

/-- Stored angular row `46` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 46`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_46_check :
    evFam2_46 = evenFamRow 2 46 ∧ signedGuardCheck 160 71 301 evFam2_46 = true := by
  decide +kernel

/-- Stored angular row `47` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 47`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_47_check :
    evFam2_47 = evenFamRow 2 47 ∧ signedGuardCheck 160 71 301 evFam2_47 = true := by
  decide +kernel

/-- Stored angular row `48` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 48`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_48_check :
    evFam2_48 = evenFamRow 2 48 ∧ signedGuardCheck 160 71 301 evFam2_48 = true := by
  decide +kernel

/-- Stored angular row `49` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 49`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_49_check :
    evFam2_49 = evenFamRow 2 49 ∧ signedGuardCheck 160 71 301 evFam2_49 = true := by
  decide +kernel

/-- Stored angular row `50` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 50`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_50_check :
    evFam2_50 = evenFamRow 2 50 ∧ signedGuardCheck 160 71 301 evFam2_50 = true := by
  decide +kernel

/-- Stored angular row `51` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 51`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_51_check :
    evFam2_51 = evenFamRow 2 51 ∧ signedGuardCheck 160 71 301 evFam2_51 = true := by
  decide +kernel

/-- Stored angular row `52` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 52`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_52_check :
    evFam2_52 = evenFamRow 2 52 ∧ signedGuardCheck 160 71 301 evFam2_52 = true := by
  decide +kernel

/-- Stored angular row `53` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 53`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_53_check :
    evFam2_53 = evenFamRow 2 53 ∧ signedGuardCheck 160 71 301 evFam2_53 = true := by
  decide +kernel

/-- Stored angular row `54` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 54`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_54_check :
    evFam2_54 = evenFamRow 2 54 ∧ signedGuardCheck 160 71 301 evFam2_54 = true := by
  decide +kernel

/-- Stored angular row `55` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 55`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_55_check :
    evFam2_55 = evenFamRow 2 55 ∧ signedGuardCheck 160 71 301 evFam2_55 = true := by
  decide +kernel

/-- Stored angular row `56` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 56`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_56_check :
    evFam2_56 = evenFamRow 2 56 ∧ signedGuardCheck 160 71 301 evFam2_56 = true := by
  decide +kernel

/-- Stored angular row `57` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 57`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_57_check :
    evFam2_57 = evenFamRow 2 57 ∧ signedGuardCheck 160 71 301 evFam2_57 = true := by
  decide +kernel

/-- Stored angular row `58` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 58`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_58_check :
    evFam2_58 = evenFamRow 2 58 ∧ signedGuardCheck 160 71 301 evFam2_58 = true := by
  decide +kernel

/-- Stored angular row `59` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 59`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_59_check :
    evFam2_59 = evenFamRow 2 59 ∧ signedGuardCheck 160 71 301 evFam2_59 = true := by
  decide +kernel

/-- Stored angular row `60` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 60`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_60_check :
    evFam2_60 = evenFamRow 2 60 ∧ signedGuardCheck 160 71 301 evFam2_60 = true := by
  decide +kernel

/-- Stored angular row `61` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 61`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_61_check :
    evFam2_61 = evenFamRow 2 61 ∧ signedGuardCheck 160 71 301 evFam2_61 = true := by
  decide +kernel

/-- Stored angular row `62` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 62`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_62_check :
    evFam2_62 = evenFamRow 2 62 ∧ signedGuardCheck 160 71 301 evFam2_62 = true := by
  decide +kernel

/-- Stored angular row `63` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 63`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_63_check :
    evFam2_63 = evenFamRow 2 63 ∧ signedGuardCheck 160 71 301 evFam2_63 = true := by
  decide +kernel

/-- Stored angular row `64` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 64`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_64_check :
    evFam2_64 = evenFamRow 2 64 ∧ signedGuardCheck 160 71 301 evFam2_64 = true := by
  decide +kernel

/-- Stored angular row `65` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 65`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_65_check :
    evFam2_65 = evenFamRow 2 65 ∧ signedGuardCheck 160 71 301 evFam2_65 = true := by
  decide +kernel

/-- Stored angular row `66` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 66`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_66_check :
    evFam2_66 = evenFamRow 2 66 ∧ signedGuardCheck 160 71 301 evFam2_66 = true := by
  decide +kernel

/-- Stored angular row `67` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 67`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_67_check :
    evFam2_67 = evenFamRow 2 67 ∧ signedGuardCheck 160 71 301 evFam2_67 = true := by
  decide +kernel

/-- Stored angular row `68` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 68`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_68_check :
    evFam2_68 = evenFamRow 2 68 ∧ signedGuardCheck 160 71 301 evFam2_68 = true := by
  decide +kernel

/-- Stored angular row `69` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 69`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_69_check :
    evFam2_69 = evenFamRow 2 69 ∧ signedGuardCheck 160 71 301 evFam2_69 = true := by
  decide +kernel

/-- Stored angular row `70` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 70`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_70_check :
    evFam2_70 = evenFamRow 2 70 ∧ signedGuardCheck 160 71 301 evFam2_70 = true := by
  decide +kernel

/-- Stored angular row `71` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 71`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_71_check :
    evFam2_71 = evenFamRow 2 71 ∧ signedGuardCheck 160 71 301 evFam2_71 = true := by
  decide +kernel

/-- Stored angular row `72` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 72`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_72_check :
    evFam2_72 = evenFamRow 2 72 ∧ signedGuardCheck 160 71 301 evFam2_72 = true := by
  decide +kernel

/-- Stored angular row `73` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 73`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_73_check :
    evFam2_73 = evenFamRow 2 73 ∧ signedGuardCheck 160 71 301 evFam2_73 = true := by
  decide +kernel

/-- Stored angular row `74` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 74`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_74_check :
    evFam2_74 = evenFamRow 2 74 ∧ signedGuardCheck 160 71 301 evFam2_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
