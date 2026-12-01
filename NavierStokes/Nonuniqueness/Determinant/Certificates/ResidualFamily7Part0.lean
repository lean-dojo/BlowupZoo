/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily7
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 7, indices 0 to 74

Every stored row of family `7` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `7` (the pressure rows) equals `resFamRow 7 0` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_0_check :
    resFam7_0 = resFamRow 7 0 ∧ signedGuardCheck 160 71 301 resFam7_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `7` (the pressure rows) equals `resFamRow 7 1` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_1_check :
    resFam7_1 = resFamRow 7 1 ∧ signedGuardCheck 160 71 301 resFam7_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `7` (the pressure rows) equals `resFamRow 7 2` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_2_check :
    resFam7_2 = resFamRow 7 2 ∧ signedGuardCheck 160 71 301 resFam7_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `7` (the pressure rows) equals `resFamRow 7 3` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_3_check :
    resFam7_3 = resFamRow 7 3 ∧ signedGuardCheck 160 71 301 resFam7_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `7` (the pressure rows) equals `resFamRow 7 4` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_4_check :
    resFam7_4 = resFamRow 7 4 ∧ signedGuardCheck 160 71 301 resFam7_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `7` (the pressure rows) equals `resFamRow 7 5` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_5_check :
    resFam7_5 = resFamRow 7 5 ∧ signedGuardCheck 160 71 301 resFam7_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `7` (the pressure rows) equals `resFamRow 7 6` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_6_check :
    resFam7_6 = resFamRow 7 6 ∧ signedGuardCheck 160 71 301 resFam7_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `7` (the pressure rows) equals `resFamRow 7 7` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_7_check :
    resFam7_7 = resFamRow 7 7 ∧ signedGuardCheck 160 71 301 resFam7_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `7` (the pressure rows) equals `resFamRow 7 8` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_8_check :
    resFam7_8 = resFamRow 7 8 ∧ signedGuardCheck 160 71 301 resFam7_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `7` (the pressure rows) equals `resFamRow 7 9` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_9_check :
    resFam7_9 = resFamRow 7 9 ∧ signedGuardCheck 160 71 301 resFam7_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `7` (the pressure rows) equals `resFamRow 7 10`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_10_check :
    resFam7_10 = resFamRow 7 10 ∧ signedGuardCheck 160 71 301 resFam7_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `7` (the pressure rows) equals `resFamRow 7 11`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_11_check :
    resFam7_11 = resFamRow 7 11 ∧ signedGuardCheck 160 71 301 resFam7_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `7` (the pressure rows) equals `resFamRow 7 12`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_12_check :
    resFam7_12 = resFamRow 7 12 ∧ signedGuardCheck 160 71 301 resFam7_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `7` (the pressure rows) equals `resFamRow 7 13`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_13_check :
    resFam7_13 = resFamRow 7 13 ∧ signedGuardCheck 160 71 301 resFam7_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `7` (the pressure rows) equals `resFamRow 7 14`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_14_check :
    resFam7_14 = resFamRow 7 14 ∧ signedGuardCheck 160 71 301 resFam7_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `7` (the pressure rows) equals `resFamRow 7 15`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_15_check :
    resFam7_15 = resFamRow 7 15 ∧ signedGuardCheck 160 71 301 resFam7_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `7` (the pressure rows) equals `resFamRow 7 16`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_16_check :
    resFam7_16 = resFamRow 7 16 ∧ signedGuardCheck 160 71 301 resFam7_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `7` (the pressure rows) equals `resFamRow 7 17`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_17_check :
    resFam7_17 = resFamRow 7 17 ∧ signedGuardCheck 160 71 301 resFam7_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `7` (the pressure rows) equals `resFamRow 7 18`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_18_check :
    resFam7_18 = resFamRow 7 18 ∧ signedGuardCheck 160 71 301 resFam7_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `7` (the pressure rows) equals `resFamRow 7 19`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_19_check :
    resFam7_19 = resFamRow 7 19 ∧ signedGuardCheck 160 71 301 resFam7_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `7` (the pressure rows) equals `resFamRow 7 20`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_20_check :
    resFam7_20 = resFamRow 7 20 ∧ signedGuardCheck 160 71 301 resFam7_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `7` (the pressure rows) equals `resFamRow 7 21`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_21_check :
    resFam7_21 = resFamRow 7 21 ∧ signedGuardCheck 160 71 301 resFam7_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `7` (the pressure rows) equals `resFamRow 7 22`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_22_check :
    resFam7_22 = resFamRow 7 22 ∧ signedGuardCheck 160 71 301 resFam7_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `7` (the pressure rows) equals `resFamRow 7 23`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_23_check :
    resFam7_23 = resFamRow 7 23 ∧ signedGuardCheck 160 71 301 resFam7_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `7` (the pressure rows) equals `resFamRow 7 24`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_24_check :
    resFam7_24 = resFamRow 7 24 ∧ signedGuardCheck 160 71 301 resFam7_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `7` (the pressure rows) equals `resFamRow 7 25`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_25_check :
    resFam7_25 = resFamRow 7 25 ∧ signedGuardCheck 160 71 301 resFam7_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `7` (the pressure rows) equals `resFamRow 7 26`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_26_check :
    resFam7_26 = resFamRow 7 26 ∧ signedGuardCheck 160 71 301 resFam7_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `7` (the pressure rows) equals `resFamRow 7 27`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_27_check :
    resFam7_27 = resFamRow 7 27 ∧ signedGuardCheck 160 71 301 resFam7_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `7` (the pressure rows) equals `resFamRow 7 28`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_28_check :
    resFam7_28 = resFamRow 7 28 ∧ signedGuardCheck 160 71 301 resFam7_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `7` (the pressure rows) equals `resFamRow 7 29`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_29_check :
    resFam7_29 = resFamRow 7 29 ∧ signedGuardCheck 160 71 301 resFam7_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `7` (the pressure rows) equals `resFamRow 7 30`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_30_check :
    resFam7_30 = resFamRow 7 30 ∧ signedGuardCheck 160 71 301 resFam7_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `7` (the pressure rows) equals `resFamRow 7 31`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_31_check :
    resFam7_31 = resFamRow 7 31 ∧ signedGuardCheck 160 71 301 resFam7_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `7` (the pressure rows) equals `resFamRow 7 32`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_32_check :
    resFam7_32 = resFamRow 7 32 ∧ signedGuardCheck 160 71 301 resFam7_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `7` (the pressure rows) equals `resFamRow 7 33`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_33_check :
    resFam7_33 = resFamRow 7 33 ∧ signedGuardCheck 160 71 301 resFam7_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `7` (the pressure rows) equals `resFamRow 7 34`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_34_check :
    resFam7_34 = resFamRow 7 34 ∧ signedGuardCheck 160 71 301 resFam7_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `7` (the pressure rows) equals `resFamRow 7 35`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_35_check :
    resFam7_35 = resFamRow 7 35 ∧ signedGuardCheck 160 71 301 resFam7_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `7` (the pressure rows) equals `resFamRow 7 36`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_36_check :
    resFam7_36 = resFamRow 7 36 ∧ signedGuardCheck 160 71 301 resFam7_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `7` (the pressure rows) equals `resFamRow 7 37`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_37_check :
    resFam7_37 = resFamRow 7 37 ∧ signedGuardCheck 160 71 301 resFam7_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `7` (the pressure rows) equals `resFamRow 7 38`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_38_check :
    resFam7_38 = resFamRow 7 38 ∧ signedGuardCheck 160 71 301 resFam7_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `7` (the pressure rows) equals `resFamRow 7 39`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_39_check :
    resFam7_39 = resFamRow 7 39 ∧ signedGuardCheck 160 71 301 resFam7_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `7` (the pressure rows) equals `resFamRow 7 40`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_40_check :
    resFam7_40 = resFamRow 7 40 ∧ signedGuardCheck 160 71 301 resFam7_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `7` (the pressure rows) equals `resFamRow 7 41`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_41_check :
    resFam7_41 = resFamRow 7 41 ∧ signedGuardCheck 160 71 301 resFam7_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `7` (the pressure rows) equals `resFamRow 7 42`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_42_check :
    resFam7_42 = resFamRow 7 42 ∧ signedGuardCheck 160 71 301 resFam7_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `7` (the pressure rows) equals `resFamRow 7 43`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_43_check :
    resFam7_43 = resFamRow 7 43 ∧ signedGuardCheck 160 71 301 resFam7_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `7` (the pressure rows) equals `resFamRow 7 44`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_44_check :
    resFam7_44 = resFamRow 7 44 ∧ signedGuardCheck 160 71 301 resFam7_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `7` (the pressure rows) equals `resFamRow 7 45`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_45_check :
    resFam7_45 = resFamRow 7 45 ∧ signedGuardCheck 160 71 301 resFam7_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `7` (the pressure rows) equals `resFamRow 7 46`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_46_check :
    resFam7_46 = resFamRow 7 46 ∧ signedGuardCheck 160 71 301 resFam7_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `7` (the pressure rows) equals `resFamRow 7 47`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_47_check :
    resFam7_47 = resFamRow 7 47 ∧ signedGuardCheck 160 71 301 resFam7_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `7` (the pressure rows) equals `resFamRow 7 48`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_48_check :
    resFam7_48 = resFamRow 7 48 ∧ signedGuardCheck 160 71 301 resFam7_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `7` (the pressure rows) equals `resFamRow 7 49`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_49_check :
    resFam7_49 = resFamRow 7 49 ∧ signedGuardCheck 160 71 301 resFam7_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `7` (the pressure rows) equals `resFamRow 7 50`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_50_check :
    resFam7_50 = resFamRow 7 50 ∧ signedGuardCheck 160 71 301 resFam7_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `7` (the pressure rows) equals `resFamRow 7 51`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_51_check :
    resFam7_51 = resFamRow 7 51 ∧ signedGuardCheck 160 71 301 resFam7_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `7` (the pressure rows) equals `resFamRow 7 52`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_52_check :
    resFam7_52 = resFamRow 7 52 ∧ signedGuardCheck 160 71 301 resFam7_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `7` (the pressure rows) equals `resFamRow 7 53`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_53_check :
    resFam7_53 = resFamRow 7 53 ∧ signedGuardCheck 160 71 301 resFam7_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `7` (the pressure rows) equals `resFamRow 7 54`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_54_check :
    resFam7_54 = resFamRow 7 54 ∧ signedGuardCheck 160 71 301 resFam7_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `7` (the pressure rows) equals `resFamRow 7 55`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_55_check :
    resFam7_55 = resFamRow 7 55 ∧ signedGuardCheck 160 71 301 resFam7_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `7` (the pressure rows) equals `resFamRow 7 56`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_56_check :
    resFam7_56 = resFamRow 7 56 ∧ signedGuardCheck 160 71 301 resFam7_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `7` (the pressure rows) equals `resFamRow 7 57`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_57_check :
    resFam7_57 = resFamRow 7 57 ∧ signedGuardCheck 160 71 301 resFam7_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `7` (the pressure rows) equals `resFamRow 7 58`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_58_check :
    resFam7_58 = resFamRow 7 58 ∧ signedGuardCheck 160 71 301 resFam7_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `7` (the pressure rows) equals `resFamRow 7 59`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_59_check :
    resFam7_59 = resFamRow 7 59 ∧ signedGuardCheck 160 71 301 resFam7_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `7` (the pressure rows) equals `resFamRow 7 60`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_60_check :
    resFam7_60 = resFamRow 7 60 ∧ signedGuardCheck 160 71 301 resFam7_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `7` (the pressure rows) equals `resFamRow 7 61`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_61_check :
    resFam7_61 = resFamRow 7 61 ∧ signedGuardCheck 160 71 301 resFam7_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `7` (the pressure rows) equals `resFamRow 7 62`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_62_check :
    resFam7_62 = resFamRow 7 62 ∧ signedGuardCheck 160 71 301 resFam7_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `7` (the pressure rows) equals `resFamRow 7 63`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_63_check :
    resFam7_63 = resFamRow 7 63 ∧ signedGuardCheck 160 71 301 resFam7_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `7` (the pressure rows) equals `resFamRow 7 64`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_64_check :
    resFam7_64 = resFamRow 7 64 ∧ signedGuardCheck 160 71 301 resFam7_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `7` (the pressure rows) equals `resFamRow 7 65`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_65_check :
    resFam7_65 = resFamRow 7 65 ∧ signedGuardCheck 160 71 301 resFam7_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `7` (the pressure rows) equals `resFamRow 7 66`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_66_check :
    resFam7_66 = resFamRow 7 66 ∧ signedGuardCheck 160 71 301 resFam7_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `7` (the pressure rows) equals `resFamRow 7 67`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_67_check :
    resFam7_67 = resFamRow 7 67 ∧ signedGuardCheck 160 71 301 resFam7_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `7` (the pressure rows) equals `resFamRow 7 68`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_68_check :
    resFam7_68 = resFamRow 7 68 ∧ signedGuardCheck 160 71 301 resFam7_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `7` (the pressure rows) equals `resFamRow 7 69`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_69_check :
    resFam7_69 = resFamRow 7 69 ∧ signedGuardCheck 160 71 301 resFam7_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `7` (the pressure rows) equals `resFamRow 7 70`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_70_check :
    resFam7_70 = resFamRow 7 70 ∧ signedGuardCheck 160 71 301 resFam7_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `7` (the pressure rows) equals `resFamRow 7 71`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_71_check :
    resFam7_71 = resFamRow 7 71 ∧ signedGuardCheck 160 71 301 resFam7_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `7` (the pressure rows) equals `resFamRow 7 72`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_72_check :
    resFam7_72 = resFamRow 7 72 ∧ signedGuardCheck 160 71 301 resFam7_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `7` (the pressure rows) equals `resFamRow 7 73`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_73_check :
    resFam7_73 = resFamRow 7 73 ∧ signedGuardCheck 160 71 301 resFam7_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `7` (the pressure rows) equals `resFamRow 7 74`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_74_check :
    resFam7_74 = resFamRow 7 74 ∧ signedGuardCheck 160 71 301 resFam7_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
