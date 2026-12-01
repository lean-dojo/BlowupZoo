/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily13
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 13, indices 0 to 74

Every stored row of family `13` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `13` (the profile polar rows) equals
`resFamRow 13 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_0_check :
    resFam13_0 = resFamRow 13 0 ∧ signedGuardCheck 160 71 302 resFam13_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `13` (the profile polar rows) equals
`resFamRow 13 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_1_check :
    resFam13_1 = resFamRow 13 1 ∧ signedGuardCheck 160 71 302 resFam13_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `13` (the profile polar rows) equals
`resFamRow 13 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_2_check :
    resFam13_2 = resFamRow 13 2 ∧ signedGuardCheck 160 71 302 resFam13_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `13` (the profile polar rows) equals
`resFamRow 13 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_3_check :
    resFam13_3 = resFamRow 13 3 ∧ signedGuardCheck 160 71 302 resFam13_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `13` (the profile polar rows) equals
`resFamRow 13 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_4_check :
    resFam13_4 = resFamRow 13 4 ∧ signedGuardCheck 160 71 302 resFam13_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `13` (the profile polar rows) equals
`resFamRow 13 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_5_check :
    resFam13_5 = resFamRow 13 5 ∧ signedGuardCheck 160 71 302 resFam13_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `13` (the profile polar rows) equals
`resFamRow 13 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_6_check :
    resFam13_6 = resFamRow 13 6 ∧ signedGuardCheck 160 71 302 resFam13_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `13` (the profile polar rows) equals
`resFamRow 13 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_7_check :
    resFam13_7 = resFamRow 13 7 ∧ signedGuardCheck 160 71 302 resFam13_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `13` (the profile polar rows) equals
`resFamRow 13 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_8_check :
    resFam13_8 = resFamRow 13 8 ∧ signedGuardCheck 160 71 302 resFam13_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `13` (the profile polar rows) equals
`resFamRow 13 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_9_check :
    resFam13_9 = resFamRow 13 9 ∧ signedGuardCheck 160 71 302 resFam13_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `13` (the profile polar rows) equals
`resFamRow 13 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_10_check :
    resFam13_10 = resFamRow 13 10 ∧ signedGuardCheck 160 71 302 resFam13_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `13` (the profile polar rows) equals
`resFamRow 13 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_11_check :
    resFam13_11 = resFamRow 13 11 ∧ signedGuardCheck 160 71 302 resFam13_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `13` (the profile polar rows) equals
`resFamRow 13 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_12_check :
    resFam13_12 = resFamRow 13 12 ∧ signedGuardCheck 160 71 302 resFam13_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `13` (the profile polar rows) equals
`resFamRow 13 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_13_check :
    resFam13_13 = resFamRow 13 13 ∧ signedGuardCheck 160 71 302 resFam13_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `13` (the profile polar rows) equals
`resFamRow 13 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_14_check :
    resFam13_14 = resFamRow 13 14 ∧ signedGuardCheck 160 71 302 resFam13_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `13` (the profile polar rows) equals
`resFamRow 13 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_15_check :
    resFam13_15 = resFamRow 13 15 ∧ signedGuardCheck 160 71 302 resFam13_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `13` (the profile polar rows) equals
`resFamRow 13 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_16_check :
    resFam13_16 = resFamRow 13 16 ∧ signedGuardCheck 160 71 302 resFam13_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `13` (the profile polar rows) equals
`resFamRow 13 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_17_check :
    resFam13_17 = resFamRow 13 17 ∧ signedGuardCheck 160 71 302 resFam13_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `13` (the profile polar rows) equals
`resFamRow 13 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_18_check :
    resFam13_18 = resFamRow 13 18 ∧ signedGuardCheck 160 71 302 resFam13_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `13` (the profile polar rows) equals
`resFamRow 13 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_19_check :
    resFam13_19 = resFamRow 13 19 ∧ signedGuardCheck 160 71 302 resFam13_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `13` (the profile polar rows) equals
`resFamRow 13 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_20_check :
    resFam13_20 = resFamRow 13 20 ∧ signedGuardCheck 160 71 302 resFam13_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `13` (the profile polar rows) equals
`resFamRow 13 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_21_check :
    resFam13_21 = resFamRow 13 21 ∧ signedGuardCheck 160 71 302 resFam13_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `13` (the profile polar rows) equals
`resFamRow 13 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_22_check :
    resFam13_22 = resFamRow 13 22 ∧ signedGuardCheck 160 71 302 resFam13_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `13` (the profile polar rows) equals
`resFamRow 13 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_23_check :
    resFam13_23 = resFamRow 13 23 ∧ signedGuardCheck 160 71 302 resFam13_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `13` (the profile polar rows) equals
`resFamRow 13 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_24_check :
    resFam13_24 = resFamRow 13 24 ∧ signedGuardCheck 160 71 302 resFam13_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `13` (the profile polar rows) equals
`resFamRow 13 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_25_check :
    resFam13_25 = resFamRow 13 25 ∧ signedGuardCheck 160 71 302 resFam13_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `13` (the profile polar rows) equals
`resFamRow 13 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_26_check :
    resFam13_26 = resFamRow 13 26 ∧ signedGuardCheck 160 71 302 resFam13_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `13` (the profile polar rows) equals
`resFamRow 13 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_27_check :
    resFam13_27 = resFamRow 13 27 ∧ signedGuardCheck 160 71 302 resFam13_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `13` (the profile polar rows) equals
`resFamRow 13 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_28_check :
    resFam13_28 = resFamRow 13 28 ∧ signedGuardCheck 160 71 302 resFam13_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `13` (the profile polar rows) equals
`resFamRow 13 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_29_check :
    resFam13_29 = resFamRow 13 29 ∧ signedGuardCheck 160 71 302 resFam13_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `13` (the profile polar rows) equals
`resFamRow 13 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_30_check :
    resFam13_30 = resFamRow 13 30 ∧ signedGuardCheck 160 71 302 resFam13_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `13` (the profile polar rows) equals
`resFamRow 13 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_31_check :
    resFam13_31 = resFamRow 13 31 ∧ signedGuardCheck 160 71 302 resFam13_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `13` (the profile polar rows) equals
`resFamRow 13 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_32_check :
    resFam13_32 = resFamRow 13 32 ∧ signedGuardCheck 160 71 302 resFam13_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `13` (the profile polar rows) equals
`resFamRow 13 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_33_check :
    resFam13_33 = resFamRow 13 33 ∧ signedGuardCheck 160 71 302 resFam13_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `13` (the profile polar rows) equals
`resFamRow 13 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_34_check :
    resFam13_34 = resFamRow 13 34 ∧ signedGuardCheck 160 71 302 resFam13_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `13` (the profile polar rows) equals
`resFamRow 13 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_35_check :
    resFam13_35 = resFamRow 13 35 ∧ signedGuardCheck 160 71 302 resFam13_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `13` (the profile polar rows) equals
`resFamRow 13 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_36_check :
    resFam13_36 = resFamRow 13 36 ∧ signedGuardCheck 160 71 302 resFam13_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `13` (the profile polar rows) equals
`resFamRow 13 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_37_check :
    resFam13_37 = resFamRow 13 37 ∧ signedGuardCheck 160 71 302 resFam13_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `13` (the profile polar rows) equals
`resFamRow 13 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_38_check :
    resFam13_38 = resFamRow 13 38 ∧ signedGuardCheck 160 71 302 resFam13_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `13` (the profile polar rows) equals
`resFamRow 13 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_39_check :
    resFam13_39 = resFamRow 13 39 ∧ signedGuardCheck 160 71 302 resFam13_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `13` (the profile polar rows) equals
`resFamRow 13 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_40_check :
    resFam13_40 = resFamRow 13 40 ∧ signedGuardCheck 160 71 302 resFam13_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `13` (the profile polar rows) equals
`resFamRow 13 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_41_check :
    resFam13_41 = resFamRow 13 41 ∧ signedGuardCheck 160 71 302 resFam13_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `13` (the profile polar rows) equals
`resFamRow 13 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_42_check :
    resFam13_42 = resFamRow 13 42 ∧ signedGuardCheck 160 71 302 resFam13_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `13` (the profile polar rows) equals
`resFamRow 13 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_43_check :
    resFam13_43 = resFamRow 13 43 ∧ signedGuardCheck 160 71 302 resFam13_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `13` (the profile polar rows) equals
`resFamRow 13 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_44_check :
    resFam13_44 = resFamRow 13 44 ∧ signedGuardCheck 160 71 302 resFam13_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `13` (the profile polar rows) equals
`resFamRow 13 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_45_check :
    resFam13_45 = resFamRow 13 45 ∧ signedGuardCheck 160 71 302 resFam13_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `13` (the profile polar rows) equals
`resFamRow 13 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_46_check :
    resFam13_46 = resFamRow 13 46 ∧ signedGuardCheck 160 71 302 resFam13_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `13` (the profile polar rows) equals
`resFamRow 13 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_47_check :
    resFam13_47 = resFamRow 13 47 ∧ signedGuardCheck 160 71 302 resFam13_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `13` (the profile polar rows) equals
`resFamRow 13 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_48_check :
    resFam13_48 = resFamRow 13 48 ∧ signedGuardCheck 160 71 302 resFam13_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `13` (the profile polar rows) equals
`resFamRow 13 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_49_check :
    resFam13_49 = resFamRow 13 49 ∧ signedGuardCheck 160 71 302 resFam13_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `13` (the profile polar rows) equals
`resFamRow 13 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_50_check :
    resFam13_50 = resFamRow 13 50 ∧ signedGuardCheck 160 71 302 resFam13_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `13` (the profile polar rows) equals
`resFamRow 13 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_51_check :
    resFam13_51 = resFamRow 13 51 ∧ signedGuardCheck 160 71 302 resFam13_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `13` (the profile polar rows) equals
`resFamRow 13 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_52_check :
    resFam13_52 = resFamRow 13 52 ∧ signedGuardCheck 160 71 302 resFam13_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `13` (the profile polar rows) equals
`resFamRow 13 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_53_check :
    resFam13_53 = resFamRow 13 53 ∧ signedGuardCheck 160 71 302 resFam13_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `13` (the profile polar rows) equals
`resFamRow 13 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_54_check :
    resFam13_54 = resFamRow 13 54 ∧ signedGuardCheck 160 71 302 resFam13_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `13` (the profile polar rows) equals
`resFamRow 13 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_55_check :
    resFam13_55 = resFamRow 13 55 ∧ signedGuardCheck 160 71 302 resFam13_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `13` (the profile polar rows) equals
`resFamRow 13 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_56_check :
    resFam13_56 = resFamRow 13 56 ∧ signedGuardCheck 160 71 302 resFam13_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `13` (the profile polar rows) equals
`resFamRow 13 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_57_check :
    resFam13_57 = resFamRow 13 57 ∧ signedGuardCheck 160 71 302 resFam13_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `13` (the profile polar rows) equals
`resFamRow 13 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_58_check :
    resFam13_58 = resFamRow 13 58 ∧ signedGuardCheck 160 71 302 resFam13_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `13` (the profile polar rows) equals
`resFamRow 13 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_59_check :
    resFam13_59 = resFamRow 13 59 ∧ signedGuardCheck 160 71 302 resFam13_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `13` (the profile polar rows) equals
`resFamRow 13 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_60_check :
    resFam13_60 = resFamRow 13 60 ∧ signedGuardCheck 160 71 302 resFam13_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `13` (the profile polar rows) equals
`resFamRow 13 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_61_check :
    resFam13_61 = resFamRow 13 61 ∧ signedGuardCheck 160 71 302 resFam13_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `13` (the profile polar rows) equals
`resFamRow 13 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_62_check :
    resFam13_62 = resFamRow 13 62 ∧ signedGuardCheck 160 71 302 resFam13_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `13` (the profile polar rows) equals
`resFamRow 13 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_63_check :
    resFam13_63 = resFamRow 13 63 ∧ signedGuardCheck 160 71 302 resFam13_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `13` (the profile polar rows) equals
`resFamRow 13 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_64_check :
    resFam13_64 = resFamRow 13 64 ∧ signedGuardCheck 160 71 302 resFam13_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `13` (the profile polar rows) equals
`resFamRow 13 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_65_check :
    resFam13_65 = resFamRow 13 65 ∧ signedGuardCheck 160 71 302 resFam13_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `13` (the profile polar rows) equals
`resFamRow 13 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_66_check :
    resFam13_66 = resFamRow 13 66 ∧ signedGuardCheck 160 71 302 resFam13_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `13` (the profile polar rows) equals
`resFamRow 13 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_67_check :
    resFam13_67 = resFamRow 13 67 ∧ signedGuardCheck 160 71 302 resFam13_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `13` (the profile polar rows) equals
`resFamRow 13 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_68_check :
    resFam13_68 = resFamRow 13 68 ∧ signedGuardCheck 160 71 302 resFam13_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `13` (the profile polar rows) equals
`resFamRow 13 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_69_check :
    resFam13_69 = resFamRow 13 69 ∧ signedGuardCheck 160 71 302 resFam13_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `13` (the profile polar rows) equals
`resFamRow 13 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_70_check :
    resFam13_70 = resFamRow 13 70 ∧ signedGuardCheck 160 71 302 resFam13_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `13` (the profile polar rows) equals
`resFamRow 13 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_71_check :
    resFam13_71 = resFamRow 13 71 ∧ signedGuardCheck 160 71 302 resFam13_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `13` (the profile polar rows) equals
`resFamRow 13 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_72_check :
    resFam13_72 = resFamRow 13 72 ∧ signedGuardCheck 160 71 302 resFam13_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `13` (the profile polar rows) equals
`resFamRow 13 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_73_check :
    resFam13_73 = resFamRow 13 73 ∧ signedGuardCheck 160 71 302 resFam13_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `13` (the profile polar rows) equals
`resFamRow 13 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_74_check :
    resFam13_74 = resFamRow 13 74 ∧ signedGuardCheck 160 71 302 resFam13_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
