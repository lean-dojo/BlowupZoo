/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily17
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 17, indices 0 to 74

Every stored row of family `17` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_0_check :
    resFam17_0 = resFamRow 17 0 ∧ signedGuardCheck 160 71 302 resFam17_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_1_check :
    resFam17_1 = resFamRow 17 1 ∧ signedGuardCheck 160 71 302 resFam17_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_2_check :
    resFam17_2 = resFamRow 17 2 ∧ signedGuardCheck 160 71 302 resFam17_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_3_check :
    resFam17_3 = resFamRow 17 3 ∧ signedGuardCheck 160 71 302 resFam17_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_4_check :
    resFam17_4 = resFamRow 17 4 ∧ signedGuardCheck 160 71 302 resFam17_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_5_check :
    resFam17_5 = resFamRow 17 5 ∧ signedGuardCheck 160 71 302 resFam17_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_6_check :
    resFam17_6 = resFamRow 17 6 ∧ signedGuardCheck 160 71 302 resFam17_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_7_check :
    resFam17_7 = resFamRow 17 7 ∧ signedGuardCheck 160 71 302 resFam17_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_8_check :
    resFam17_8 = resFamRow 17 8 ∧ signedGuardCheck 160 71 302 resFam17_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_9_check :
    resFam17_9 = resFamRow 17 9 ∧ signedGuardCheck 160 71 302 resFam17_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_10_check :
    resFam17_10 = resFamRow 17 10 ∧ signedGuardCheck 160 71 302 resFam17_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_11_check :
    resFam17_11 = resFamRow 17 11 ∧ signedGuardCheck 160 71 302 resFam17_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_12_check :
    resFam17_12 = resFamRow 17 12 ∧ signedGuardCheck 160 71 302 resFam17_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_13_check :
    resFam17_13 = resFamRow 17 13 ∧ signedGuardCheck 160 71 302 resFam17_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_14_check :
    resFam17_14 = resFamRow 17 14 ∧ signedGuardCheck 160 71 302 resFam17_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_15_check :
    resFam17_15 = resFamRow 17 15 ∧ signedGuardCheck 160 71 302 resFam17_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_16_check :
    resFam17_16 = resFamRow 17 16 ∧ signedGuardCheck 160 71 302 resFam17_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_17_check :
    resFam17_17 = resFamRow 17 17 ∧ signedGuardCheck 160 71 302 resFam17_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_18_check :
    resFam17_18 = resFamRow 17 18 ∧ signedGuardCheck 160 71 302 resFam17_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_19_check :
    resFam17_19 = resFamRow 17 19 ∧ signedGuardCheck 160 71 302 resFam17_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_20_check :
    resFam17_20 = resFamRow 17 20 ∧ signedGuardCheck 160 71 302 resFam17_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_21_check :
    resFam17_21 = resFamRow 17 21 ∧ signedGuardCheck 160 71 302 resFam17_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_22_check :
    resFam17_22 = resFamRow 17 22 ∧ signedGuardCheck 160 71 302 resFam17_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_23_check :
    resFam17_23 = resFamRow 17 23 ∧ signedGuardCheck 160 71 302 resFam17_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_24_check :
    resFam17_24 = resFamRow 17 24 ∧ signedGuardCheck 160 71 302 resFam17_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_25_check :
    resFam17_25 = resFamRow 17 25 ∧ signedGuardCheck 160 71 302 resFam17_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_26_check :
    resFam17_26 = resFamRow 17 26 ∧ signedGuardCheck 160 71 302 resFam17_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_27_check :
    resFam17_27 = resFamRow 17 27 ∧ signedGuardCheck 160 71 302 resFam17_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_28_check :
    resFam17_28 = resFamRow 17 28 ∧ signedGuardCheck 160 71 302 resFam17_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_29_check :
    resFam17_29 = resFamRow 17 29 ∧ signedGuardCheck 160 71 302 resFam17_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_30_check :
    resFam17_30 = resFamRow 17 30 ∧ signedGuardCheck 160 71 302 resFam17_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_31_check :
    resFam17_31 = resFamRow 17 31 ∧ signedGuardCheck 160 71 302 resFam17_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_32_check :
    resFam17_32 = resFamRow 17 32 ∧ signedGuardCheck 160 71 302 resFam17_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_33_check :
    resFam17_33 = resFamRow 17 33 ∧ signedGuardCheck 160 71 302 resFam17_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_34_check :
    resFam17_34 = resFamRow 17 34 ∧ signedGuardCheck 160 71 302 resFam17_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_35_check :
    resFam17_35 = resFamRow 17 35 ∧ signedGuardCheck 160 71 302 resFam17_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_36_check :
    resFam17_36 = resFamRow 17 36 ∧ signedGuardCheck 160 71 302 resFam17_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_37_check :
    resFam17_37 = resFamRow 17 37 ∧ signedGuardCheck 160 71 302 resFam17_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_38_check :
    resFam17_38 = resFamRow 17 38 ∧ signedGuardCheck 160 71 302 resFam17_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_39_check :
    resFam17_39 = resFamRow 17 39 ∧ signedGuardCheck 160 71 302 resFam17_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_40_check :
    resFam17_40 = resFamRow 17 40 ∧ signedGuardCheck 160 71 302 resFam17_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_41_check :
    resFam17_41 = resFamRow 17 41 ∧ signedGuardCheck 160 71 302 resFam17_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_42_check :
    resFam17_42 = resFamRow 17 42 ∧ signedGuardCheck 160 71 302 resFam17_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_43_check :
    resFam17_43 = resFamRow 17 43 ∧ signedGuardCheck 160 71 302 resFam17_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_44_check :
    resFam17_44 = resFamRow 17 44 ∧ signedGuardCheck 160 71 302 resFam17_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_45_check :
    resFam17_45 = resFamRow 17 45 ∧ signedGuardCheck 160 71 302 resFam17_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_46_check :
    resFam17_46 = resFamRow 17 46 ∧ signedGuardCheck 160 71 302 resFam17_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_47_check :
    resFam17_47 = resFamRow 17 47 ∧ signedGuardCheck 160 71 302 resFam17_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_48_check :
    resFam17_48 = resFamRow 17 48 ∧ signedGuardCheck 160 71 302 resFam17_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_49_check :
    resFam17_49 = resFamRow 17 49 ∧ signedGuardCheck 160 71 302 resFam17_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_50_check :
    resFam17_50 = resFamRow 17 50 ∧ signedGuardCheck 160 71 302 resFam17_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_51_check :
    resFam17_51 = resFamRow 17 51 ∧ signedGuardCheck 160 71 302 resFam17_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_52_check :
    resFam17_52 = resFamRow 17 52 ∧ signedGuardCheck 160 71 302 resFam17_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_53_check :
    resFam17_53 = resFamRow 17 53 ∧ signedGuardCheck 160 71 302 resFam17_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_54_check :
    resFam17_54 = resFamRow 17 54 ∧ signedGuardCheck 160 71 302 resFam17_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_55_check :
    resFam17_55 = resFamRow 17 55 ∧ signedGuardCheck 160 71 302 resFam17_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_56_check :
    resFam17_56 = resFamRow 17 56 ∧ signedGuardCheck 160 71 302 resFam17_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_57_check :
    resFam17_57 = resFamRow 17 57 ∧ signedGuardCheck 160 71 302 resFam17_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_58_check :
    resFam17_58 = resFamRow 17 58 ∧ signedGuardCheck 160 71 302 resFam17_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_59_check :
    resFam17_59 = resFamRow 17 59 ∧ signedGuardCheck 160 71 302 resFam17_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_60_check :
    resFam17_60 = resFamRow 17 60 ∧ signedGuardCheck 160 71 302 resFam17_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_61_check :
    resFam17_61 = resFamRow 17 61 ∧ signedGuardCheck 160 71 302 resFam17_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_62_check :
    resFam17_62 = resFamRow 17 62 ∧ signedGuardCheck 160 71 302 resFam17_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_63_check :
    resFam17_63 = resFamRow 17 63 ∧ signedGuardCheck 160 71 302 resFam17_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_64_check :
    resFam17_64 = resFamRow 17 64 ∧ signedGuardCheck 160 71 302 resFam17_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_65_check :
    resFam17_65 = resFamRow 17 65 ∧ signedGuardCheck 160 71 302 resFam17_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_66_check :
    resFam17_66 = resFamRow 17 66 ∧ signedGuardCheck 160 71 302 resFam17_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_67_check :
    resFam17_67 = resFamRow 17 67 ∧ signedGuardCheck 160 71 302 resFam17_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_68_check :
    resFam17_68 = resFamRow 17 68 ∧ signedGuardCheck 160 71 302 resFam17_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_69_check :
    resFam17_69 = resFamRow 17 69 ∧ signedGuardCheck 160 71 302 resFam17_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_70_check :
    resFam17_70 = resFamRow 17 70 ∧ signedGuardCheck 160 71 302 resFam17_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_71_check :
    resFam17_71 = resFamRow 17 71 ∧ signedGuardCheck 160 71 302 resFam17_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_72_check :
    resFam17_72 = resFamRow 17 72 ∧ signedGuardCheck 160 71 302 resFam17_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_73_check :
    resFam17_73 = resFamRow 17 73 ∧ signedGuardCheck 160 71 302 resFam17_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_74_check :
    resFam17_74 = resFamRow 17 74 ∧ signedGuardCheck 160 71 302 resFam17_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
