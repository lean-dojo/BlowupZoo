/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily6
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 6, indices 0 to 74

Every stored row of family `6` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `6` (the swirl quotients) equals `resFamRow 6 0`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_0_check :
    resFam6_0 = resFamRow 6 0 ∧ signedGuardCheck 160 71 301 resFam6_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `6` (the swirl quotients) equals `resFamRow 6 1`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_1_check :
    resFam6_1 = resFamRow 6 1 ∧ signedGuardCheck 160 71 301 resFam6_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `6` (the swirl quotients) equals `resFamRow 6 2`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_2_check :
    resFam6_2 = resFamRow 6 2 ∧ signedGuardCheck 160 71 301 resFam6_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `6` (the swirl quotients) equals `resFamRow 6 3`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_3_check :
    resFam6_3 = resFamRow 6 3 ∧ signedGuardCheck 160 71 301 resFam6_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `6` (the swirl quotients) equals `resFamRow 6 4`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_4_check :
    resFam6_4 = resFamRow 6 4 ∧ signedGuardCheck 160 71 301 resFam6_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `6` (the swirl quotients) equals `resFamRow 6 5`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_5_check :
    resFam6_5 = resFamRow 6 5 ∧ signedGuardCheck 160 71 301 resFam6_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `6` (the swirl quotients) equals `resFamRow 6 6`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_6_check :
    resFam6_6 = resFamRow 6 6 ∧ signedGuardCheck 160 71 301 resFam6_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `6` (the swirl quotients) equals `resFamRow 6 7`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_7_check :
    resFam6_7 = resFamRow 6 7 ∧ signedGuardCheck 160 71 301 resFam6_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `6` (the swirl quotients) equals `resFamRow 6 8`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_8_check :
    resFam6_8 = resFamRow 6 8 ∧ signedGuardCheck 160 71 301 resFam6_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `6` (the swirl quotients) equals `resFamRow 6 9`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_9_check :
    resFam6_9 = resFamRow 6 9 ∧ signedGuardCheck 160 71 301 resFam6_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `6` (the swirl quotients) equals `resFamRow 6 10`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_10_check :
    resFam6_10 = resFamRow 6 10 ∧ signedGuardCheck 160 71 301 resFam6_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `6` (the swirl quotients) equals `resFamRow 6 11`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_11_check :
    resFam6_11 = resFamRow 6 11 ∧ signedGuardCheck 160 71 301 resFam6_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `6` (the swirl quotients) equals `resFamRow 6 12`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_12_check :
    resFam6_12 = resFamRow 6 12 ∧ signedGuardCheck 160 71 301 resFam6_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `6` (the swirl quotients) equals `resFamRow 6 13`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_13_check :
    resFam6_13 = resFamRow 6 13 ∧ signedGuardCheck 160 71 301 resFam6_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `6` (the swirl quotients) equals `resFamRow 6 14`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_14_check :
    resFam6_14 = resFamRow 6 14 ∧ signedGuardCheck 160 71 301 resFam6_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `6` (the swirl quotients) equals `resFamRow 6 15`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_15_check :
    resFam6_15 = resFamRow 6 15 ∧ signedGuardCheck 160 71 301 resFam6_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `6` (the swirl quotients) equals `resFamRow 6 16`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_16_check :
    resFam6_16 = resFamRow 6 16 ∧ signedGuardCheck 160 71 301 resFam6_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `6` (the swirl quotients) equals `resFamRow 6 17`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_17_check :
    resFam6_17 = resFamRow 6 17 ∧ signedGuardCheck 160 71 301 resFam6_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `6` (the swirl quotients) equals `resFamRow 6 18`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_18_check :
    resFam6_18 = resFamRow 6 18 ∧ signedGuardCheck 160 71 301 resFam6_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `6` (the swirl quotients) equals `resFamRow 6 19`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_19_check :
    resFam6_19 = resFamRow 6 19 ∧ signedGuardCheck 160 71 301 resFam6_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `6` (the swirl quotients) equals `resFamRow 6 20`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_20_check :
    resFam6_20 = resFamRow 6 20 ∧ signedGuardCheck 160 71 301 resFam6_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `6` (the swirl quotients) equals `resFamRow 6 21`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_21_check :
    resFam6_21 = resFamRow 6 21 ∧ signedGuardCheck 160 71 301 resFam6_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `6` (the swirl quotients) equals `resFamRow 6 22`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_22_check :
    resFam6_22 = resFamRow 6 22 ∧ signedGuardCheck 160 71 301 resFam6_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `6` (the swirl quotients) equals `resFamRow 6 23`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_23_check :
    resFam6_23 = resFamRow 6 23 ∧ signedGuardCheck 160 71 301 resFam6_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `6` (the swirl quotients) equals `resFamRow 6 24`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_24_check :
    resFam6_24 = resFamRow 6 24 ∧ signedGuardCheck 160 71 301 resFam6_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `6` (the swirl quotients) equals `resFamRow 6 25`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_25_check :
    resFam6_25 = resFamRow 6 25 ∧ signedGuardCheck 160 71 301 resFam6_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `6` (the swirl quotients) equals `resFamRow 6 26`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_26_check :
    resFam6_26 = resFamRow 6 26 ∧ signedGuardCheck 160 71 301 resFam6_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `6` (the swirl quotients) equals `resFamRow 6 27`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_27_check :
    resFam6_27 = resFamRow 6 27 ∧ signedGuardCheck 160 71 301 resFam6_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `6` (the swirl quotients) equals `resFamRow 6 28`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_28_check :
    resFam6_28 = resFamRow 6 28 ∧ signedGuardCheck 160 71 301 resFam6_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `6` (the swirl quotients) equals `resFamRow 6 29`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_29_check :
    resFam6_29 = resFamRow 6 29 ∧ signedGuardCheck 160 71 301 resFam6_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `6` (the swirl quotients) equals `resFamRow 6 30`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_30_check :
    resFam6_30 = resFamRow 6 30 ∧ signedGuardCheck 160 71 301 resFam6_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `6` (the swirl quotients) equals `resFamRow 6 31`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_31_check :
    resFam6_31 = resFamRow 6 31 ∧ signedGuardCheck 160 71 301 resFam6_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `6` (the swirl quotients) equals `resFamRow 6 32`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_32_check :
    resFam6_32 = resFamRow 6 32 ∧ signedGuardCheck 160 71 301 resFam6_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `6` (the swirl quotients) equals `resFamRow 6 33`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_33_check :
    resFam6_33 = resFamRow 6 33 ∧ signedGuardCheck 160 71 301 resFam6_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `6` (the swirl quotients) equals `resFamRow 6 34`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_34_check :
    resFam6_34 = resFamRow 6 34 ∧ signedGuardCheck 160 71 301 resFam6_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `6` (the swirl quotients) equals `resFamRow 6 35`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_35_check :
    resFam6_35 = resFamRow 6 35 ∧ signedGuardCheck 160 71 301 resFam6_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `6` (the swirl quotients) equals `resFamRow 6 36`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_36_check :
    resFam6_36 = resFamRow 6 36 ∧ signedGuardCheck 160 71 301 resFam6_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `6` (the swirl quotients) equals `resFamRow 6 37`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_37_check :
    resFam6_37 = resFamRow 6 37 ∧ signedGuardCheck 160 71 301 resFam6_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `6` (the swirl quotients) equals `resFamRow 6 38`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_38_check :
    resFam6_38 = resFamRow 6 38 ∧ signedGuardCheck 160 71 301 resFam6_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `6` (the swirl quotients) equals `resFamRow 6 39`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_39_check :
    resFam6_39 = resFamRow 6 39 ∧ signedGuardCheck 160 71 301 resFam6_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `6` (the swirl quotients) equals `resFamRow 6 40`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_40_check :
    resFam6_40 = resFamRow 6 40 ∧ signedGuardCheck 160 71 301 resFam6_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `6` (the swirl quotients) equals `resFamRow 6 41`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_41_check :
    resFam6_41 = resFamRow 6 41 ∧ signedGuardCheck 160 71 301 resFam6_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `6` (the swirl quotients) equals `resFamRow 6 42`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_42_check :
    resFam6_42 = resFamRow 6 42 ∧ signedGuardCheck 160 71 301 resFam6_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `6` (the swirl quotients) equals `resFamRow 6 43`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_43_check :
    resFam6_43 = resFamRow 6 43 ∧ signedGuardCheck 160 71 301 resFam6_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `6` (the swirl quotients) equals `resFamRow 6 44`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_44_check :
    resFam6_44 = resFamRow 6 44 ∧ signedGuardCheck 160 71 301 resFam6_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `6` (the swirl quotients) equals `resFamRow 6 45`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_45_check :
    resFam6_45 = resFamRow 6 45 ∧ signedGuardCheck 160 71 301 resFam6_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `6` (the swirl quotients) equals `resFamRow 6 46`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_46_check :
    resFam6_46 = resFamRow 6 46 ∧ signedGuardCheck 160 71 301 resFam6_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `6` (the swirl quotients) equals `resFamRow 6 47`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_47_check :
    resFam6_47 = resFamRow 6 47 ∧ signedGuardCheck 160 71 301 resFam6_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `6` (the swirl quotients) equals `resFamRow 6 48`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_48_check :
    resFam6_48 = resFamRow 6 48 ∧ signedGuardCheck 160 71 301 resFam6_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `6` (the swirl quotients) equals `resFamRow 6 49`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_49_check :
    resFam6_49 = resFamRow 6 49 ∧ signedGuardCheck 160 71 301 resFam6_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `6` (the swirl quotients) equals `resFamRow 6 50`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_50_check :
    resFam6_50 = resFamRow 6 50 ∧ signedGuardCheck 160 71 301 resFam6_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `6` (the swirl quotients) equals `resFamRow 6 51`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_51_check :
    resFam6_51 = resFamRow 6 51 ∧ signedGuardCheck 160 71 301 resFam6_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `6` (the swirl quotients) equals `resFamRow 6 52`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_52_check :
    resFam6_52 = resFamRow 6 52 ∧ signedGuardCheck 160 71 301 resFam6_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `6` (the swirl quotients) equals `resFamRow 6 53`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_53_check :
    resFam6_53 = resFamRow 6 53 ∧ signedGuardCheck 160 71 301 resFam6_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `6` (the swirl quotients) equals `resFamRow 6 54`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_54_check :
    resFam6_54 = resFamRow 6 54 ∧ signedGuardCheck 160 71 301 resFam6_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `6` (the swirl quotients) equals `resFamRow 6 55`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_55_check :
    resFam6_55 = resFamRow 6 55 ∧ signedGuardCheck 160 71 301 resFam6_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `6` (the swirl quotients) equals `resFamRow 6 56`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_56_check :
    resFam6_56 = resFamRow 6 56 ∧ signedGuardCheck 160 71 301 resFam6_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `6` (the swirl quotients) equals `resFamRow 6 57`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_57_check :
    resFam6_57 = resFamRow 6 57 ∧ signedGuardCheck 160 71 301 resFam6_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `6` (the swirl quotients) equals `resFamRow 6 58`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_58_check :
    resFam6_58 = resFamRow 6 58 ∧ signedGuardCheck 160 71 301 resFam6_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `6` (the swirl quotients) equals `resFamRow 6 59`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_59_check :
    resFam6_59 = resFamRow 6 59 ∧ signedGuardCheck 160 71 301 resFam6_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `6` (the swirl quotients) equals `resFamRow 6 60`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_60_check :
    resFam6_60 = resFamRow 6 60 ∧ signedGuardCheck 160 71 301 resFam6_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `6` (the swirl quotients) equals `resFamRow 6 61`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_61_check :
    resFam6_61 = resFamRow 6 61 ∧ signedGuardCheck 160 71 301 resFam6_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `6` (the swirl quotients) equals `resFamRow 6 62`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_62_check :
    resFam6_62 = resFamRow 6 62 ∧ signedGuardCheck 160 71 301 resFam6_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `6` (the swirl quotients) equals `resFamRow 6 63`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_63_check :
    resFam6_63 = resFamRow 6 63 ∧ signedGuardCheck 160 71 301 resFam6_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `6` (the swirl quotients) equals `resFamRow 6 64`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_64_check :
    resFam6_64 = resFamRow 6 64 ∧ signedGuardCheck 160 71 301 resFam6_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `6` (the swirl quotients) equals `resFamRow 6 65`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_65_check :
    resFam6_65 = resFamRow 6 65 ∧ signedGuardCheck 160 71 301 resFam6_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `6` (the swirl quotients) equals `resFamRow 6 66`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_66_check :
    resFam6_66 = resFamRow 6 66 ∧ signedGuardCheck 160 71 301 resFam6_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `6` (the swirl quotients) equals `resFamRow 6 67`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_67_check :
    resFam6_67 = resFamRow 6 67 ∧ signedGuardCheck 160 71 301 resFam6_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `6` (the swirl quotients) equals `resFamRow 6 68`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_68_check :
    resFam6_68 = resFamRow 6 68 ∧ signedGuardCheck 160 71 301 resFam6_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `6` (the swirl quotients) equals `resFamRow 6 69`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_69_check :
    resFam6_69 = resFamRow 6 69 ∧ signedGuardCheck 160 71 301 resFam6_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `6` (the swirl quotients) equals `resFamRow 6 70`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_70_check :
    resFam6_70 = resFamRow 6 70 ∧ signedGuardCheck 160 71 301 resFam6_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `6` (the swirl quotients) equals `resFamRow 6 71`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_71_check :
    resFam6_71 = resFamRow 6 71 ∧ signedGuardCheck 160 71 301 resFam6_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `6` (the swirl quotients) equals `resFamRow 6 72`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_72_check :
    resFam6_72 = resFamRow 6 72 ∧ signedGuardCheck 160 71 301 resFam6_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `6` (the swirl quotients) equals `resFamRow 6 73`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_73_check :
    resFam6_73 = resFamRow 6 73 ∧ signedGuardCheck 160 71 301 resFam6_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `6` (the swirl quotients) equals `resFamRow 6 74`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_74_check :
    resFam6_74 = resFamRow 6 74 ∧ signedGuardCheck 160 71 301 resFam6_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
