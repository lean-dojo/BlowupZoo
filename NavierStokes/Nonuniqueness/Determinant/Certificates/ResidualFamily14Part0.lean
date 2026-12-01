/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily14
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 14, indices 0 to 74

Every stored row of family `14` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_0_check :
    resFam14_0 = resFamRow 14 0 ∧ signedGuardCheck 160 71 302 resFam14_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_1_check :
    resFam14_1 = resFamRow 14 1 ∧ signedGuardCheck 160 71 302 resFam14_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_2_check :
    resFam14_2 = resFamRow 14 2 ∧ signedGuardCheck 160 71 302 resFam14_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_3_check :
    resFam14_3 = resFamRow 14 3 ∧ signedGuardCheck 160 71 302 resFam14_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_4_check :
    resFam14_4 = resFamRow 14 4 ∧ signedGuardCheck 160 71 302 resFam14_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_5_check :
    resFam14_5 = resFamRow 14 5 ∧ signedGuardCheck 160 71 302 resFam14_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_6_check :
    resFam14_6 = resFamRow 14 6 ∧ signedGuardCheck 160 71 302 resFam14_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_7_check :
    resFam14_7 = resFamRow 14 7 ∧ signedGuardCheck 160 71 302 resFam14_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_8_check :
    resFam14_8 = resFamRow 14 8 ∧ signedGuardCheck 160 71 302 resFam14_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_9_check :
    resFam14_9 = resFamRow 14 9 ∧ signedGuardCheck 160 71 302 resFam14_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_10_check :
    resFam14_10 = resFamRow 14 10 ∧ signedGuardCheck 160 71 302 resFam14_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_11_check :
    resFam14_11 = resFamRow 14 11 ∧ signedGuardCheck 160 71 302 resFam14_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_12_check :
    resFam14_12 = resFamRow 14 12 ∧ signedGuardCheck 160 71 302 resFam14_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_13_check :
    resFam14_13 = resFamRow 14 13 ∧ signedGuardCheck 160 71 302 resFam14_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_14_check :
    resFam14_14 = resFamRow 14 14 ∧ signedGuardCheck 160 71 302 resFam14_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_15_check :
    resFam14_15 = resFamRow 14 15 ∧ signedGuardCheck 160 71 302 resFam14_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_16_check :
    resFam14_16 = resFamRow 14 16 ∧ signedGuardCheck 160 71 302 resFam14_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_17_check :
    resFam14_17 = resFamRow 14 17 ∧ signedGuardCheck 160 71 302 resFam14_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_18_check :
    resFam14_18 = resFamRow 14 18 ∧ signedGuardCheck 160 71 302 resFam14_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_19_check :
    resFam14_19 = resFamRow 14 19 ∧ signedGuardCheck 160 71 302 resFam14_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_20_check :
    resFam14_20 = resFamRow 14 20 ∧ signedGuardCheck 160 71 302 resFam14_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_21_check :
    resFam14_21 = resFamRow 14 21 ∧ signedGuardCheck 160 71 302 resFam14_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_22_check :
    resFam14_22 = resFamRow 14 22 ∧ signedGuardCheck 160 71 302 resFam14_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_23_check :
    resFam14_23 = resFamRow 14 23 ∧ signedGuardCheck 160 71 302 resFam14_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_24_check :
    resFam14_24 = resFamRow 14 24 ∧ signedGuardCheck 160 71 302 resFam14_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_25_check :
    resFam14_25 = resFamRow 14 25 ∧ signedGuardCheck 160 71 302 resFam14_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_26_check :
    resFam14_26 = resFamRow 14 26 ∧ signedGuardCheck 160 71 302 resFam14_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_27_check :
    resFam14_27 = resFamRow 14 27 ∧ signedGuardCheck 160 71 302 resFam14_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_28_check :
    resFam14_28 = resFamRow 14 28 ∧ signedGuardCheck 160 71 302 resFam14_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_29_check :
    resFam14_29 = resFamRow 14 29 ∧ signedGuardCheck 160 71 302 resFam14_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_30_check :
    resFam14_30 = resFamRow 14 30 ∧ signedGuardCheck 160 71 302 resFam14_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_31_check :
    resFam14_31 = resFamRow 14 31 ∧ signedGuardCheck 160 71 302 resFam14_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_32_check :
    resFam14_32 = resFamRow 14 32 ∧ signedGuardCheck 160 71 302 resFam14_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_33_check :
    resFam14_33 = resFamRow 14 33 ∧ signedGuardCheck 160 71 302 resFam14_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_34_check :
    resFam14_34 = resFamRow 14 34 ∧ signedGuardCheck 160 71 302 resFam14_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_35_check :
    resFam14_35 = resFamRow 14 35 ∧ signedGuardCheck 160 71 302 resFam14_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_36_check :
    resFam14_36 = resFamRow 14 36 ∧ signedGuardCheck 160 71 302 resFam14_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_37_check :
    resFam14_37 = resFamRow 14 37 ∧ signedGuardCheck 160 71 302 resFam14_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_38_check :
    resFam14_38 = resFamRow 14 38 ∧ signedGuardCheck 160 71 302 resFam14_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_39_check :
    resFam14_39 = resFamRow 14 39 ∧ signedGuardCheck 160 71 302 resFam14_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_40_check :
    resFam14_40 = resFamRow 14 40 ∧ signedGuardCheck 160 71 302 resFam14_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_41_check :
    resFam14_41 = resFamRow 14 41 ∧ signedGuardCheck 160 71 302 resFam14_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_42_check :
    resFam14_42 = resFamRow 14 42 ∧ signedGuardCheck 160 71 302 resFam14_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_43_check :
    resFam14_43 = resFamRow 14 43 ∧ signedGuardCheck 160 71 302 resFam14_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_44_check :
    resFam14_44 = resFamRow 14 44 ∧ signedGuardCheck 160 71 302 resFam14_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_45_check :
    resFam14_45 = resFamRow 14 45 ∧ signedGuardCheck 160 71 302 resFam14_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_46_check :
    resFam14_46 = resFamRow 14 46 ∧ signedGuardCheck 160 71 302 resFam14_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_47_check :
    resFam14_47 = resFamRow 14 47 ∧ signedGuardCheck 160 71 302 resFam14_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_48_check :
    resFam14_48 = resFamRow 14 48 ∧ signedGuardCheck 160 71 302 resFam14_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_49_check :
    resFam14_49 = resFamRow 14 49 ∧ signedGuardCheck 160 71 302 resFam14_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_50_check :
    resFam14_50 = resFamRow 14 50 ∧ signedGuardCheck 160 71 302 resFam14_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_51_check :
    resFam14_51 = resFamRow 14 51 ∧ signedGuardCheck 160 71 302 resFam14_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_52_check :
    resFam14_52 = resFamRow 14 52 ∧ signedGuardCheck 160 71 302 resFam14_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_53_check :
    resFam14_53 = resFamRow 14 53 ∧ signedGuardCheck 160 71 302 resFam14_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_54_check :
    resFam14_54 = resFamRow 14 54 ∧ signedGuardCheck 160 71 302 resFam14_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_55_check :
    resFam14_55 = resFamRow 14 55 ∧ signedGuardCheck 160 71 302 resFam14_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_56_check :
    resFam14_56 = resFamRow 14 56 ∧ signedGuardCheck 160 71 302 resFam14_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_57_check :
    resFam14_57 = resFamRow 14 57 ∧ signedGuardCheck 160 71 302 resFam14_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_58_check :
    resFam14_58 = resFamRow 14 58 ∧ signedGuardCheck 160 71 302 resFam14_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_59_check :
    resFam14_59 = resFamRow 14 59 ∧ signedGuardCheck 160 71 302 resFam14_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_60_check :
    resFam14_60 = resFamRow 14 60 ∧ signedGuardCheck 160 71 302 resFam14_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_61_check :
    resFam14_61 = resFamRow 14 61 ∧ signedGuardCheck 160 71 302 resFam14_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_62_check :
    resFam14_62 = resFamRow 14 62 ∧ signedGuardCheck 160 71 302 resFam14_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_63_check :
    resFam14_63 = resFamRow 14 63 ∧ signedGuardCheck 160 71 302 resFam14_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_64_check :
    resFam14_64 = resFamRow 14 64 ∧ signedGuardCheck 160 71 302 resFam14_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_65_check :
    resFam14_65 = resFamRow 14 65 ∧ signedGuardCheck 160 71 302 resFam14_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_66_check :
    resFam14_66 = resFamRow 14 66 ∧ signedGuardCheck 160 71 302 resFam14_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_67_check :
    resFam14_67 = resFamRow 14 67 ∧ signedGuardCheck 160 71 302 resFam14_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_68_check :
    resFam14_68 = resFamRow 14 68 ∧ signedGuardCheck 160 71 302 resFam14_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_69_check :
    resFam14_69 = resFamRow 14 69 ∧ signedGuardCheck 160 71 302 resFam14_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_70_check :
    resFam14_70 = resFamRow 14 70 ∧ signedGuardCheck 160 71 302 resFam14_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_71_check :
    resFam14_71 = resFamRow 14 71 ∧ signedGuardCheck 160 71 302 resFam14_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_72_check :
    resFam14_72 = resFamRow 14 72 ∧ signedGuardCheck 160 71 302 resFam14_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_73_check :
    resFam14_73 = resFamRow 14 73 ∧ signedGuardCheck 160 71 302 resFam14_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_74_check :
    resFam14_74 = resFamRow 14 74 ∧ signedGuardCheck 160 71 302 resFam14_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
