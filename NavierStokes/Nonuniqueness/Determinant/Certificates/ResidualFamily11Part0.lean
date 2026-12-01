/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily11
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 11, indices 0 to 74

Every stored row of family `11` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_0_check :
    resFam11_0 = resFamRow 11 0 ∧ signedGuardCheck 160 71 302 resFam11_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_1_check :
    resFam11_1 = resFamRow 11 1 ∧ signedGuardCheck 160 71 302 resFam11_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_2_check :
    resFam11_2 = resFamRow 11 2 ∧ signedGuardCheck 160 71 302 resFam11_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_3_check :
    resFam11_3 = resFamRow 11 3 ∧ signedGuardCheck 160 71 302 resFam11_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_4_check :
    resFam11_4 = resFamRow 11 4 ∧ signedGuardCheck 160 71 302 resFam11_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_5_check :
    resFam11_5 = resFamRow 11 5 ∧ signedGuardCheck 160 71 302 resFam11_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_6_check :
    resFam11_6 = resFamRow 11 6 ∧ signedGuardCheck 160 71 302 resFam11_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_7_check :
    resFam11_7 = resFamRow 11 7 ∧ signedGuardCheck 160 71 302 resFam11_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_8_check :
    resFam11_8 = resFamRow 11 8 ∧ signedGuardCheck 160 71 302 resFam11_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_9_check :
    resFam11_9 = resFamRow 11 9 ∧ signedGuardCheck 160 71 302 resFam11_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_10_check :
    resFam11_10 = resFamRow 11 10 ∧ signedGuardCheck 160 71 302 resFam11_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_11_check :
    resFam11_11 = resFamRow 11 11 ∧ signedGuardCheck 160 71 302 resFam11_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_12_check :
    resFam11_12 = resFamRow 11 12 ∧ signedGuardCheck 160 71 302 resFam11_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_13_check :
    resFam11_13 = resFamRow 11 13 ∧ signedGuardCheck 160 71 302 resFam11_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_14_check :
    resFam11_14 = resFamRow 11 14 ∧ signedGuardCheck 160 71 302 resFam11_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_15_check :
    resFam11_15 = resFamRow 11 15 ∧ signedGuardCheck 160 71 302 resFam11_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_16_check :
    resFam11_16 = resFamRow 11 16 ∧ signedGuardCheck 160 71 302 resFam11_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_17_check :
    resFam11_17 = resFamRow 11 17 ∧ signedGuardCheck 160 71 302 resFam11_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_18_check :
    resFam11_18 = resFamRow 11 18 ∧ signedGuardCheck 160 71 302 resFam11_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_19_check :
    resFam11_19 = resFamRow 11 19 ∧ signedGuardCheck 160 71 302 resFam11_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_20_check :
    resFam11_20 = resFamRow 11 20 ∧ signedGuardCheck 160 71 302 resFam11_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_21_check :
    resFam11_21 = resFamRow 11 21 ∧ signedGuardCheck 160 71 302 resFam11_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_22_check :
    resFam11_22 = resFamRow 11 22 ∧ signedGuardCheck 160 71 302 resFam11_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_23_check :
    resFam11_23 = resFamRow 11 23 ∧ signedGuardCheck 160 71 302 resFam11_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_24_check :
    resFam11_24 = resFamRow 11 24 ∧ signedGuardCheck 160 71 302 resFam11_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_25_check :
    resFam11_25 = resFamRow 11 25 ∧ signedGuardCheck 160 71 302 resFam11_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_26_check :
    resFam11_26 = resFamRow 11 26 ∧ signedGuardCheck 160 71 302 resFam11_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_27_check :
    resFam11_27 = resFamRow 11 27 ∧ signedGuardCheck 160 71 302 resFam11_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_28_check :
    resFam11_28 = resFamRow 11 28 ∧ signedGuardCheck 160 71 302 resFam11_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_29_check :
    resFam11_29 = resFamRow 11 29 ∧ signedGuardCheck 160 71 302 resFam11_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_30_check :
    resFam11_30 = resFamRow 11 30 ∧ signedGuardCheck 160 71 302 resFam11_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_31_check :
    resFam11_31 = resFamRow 11 31 ∧ signedGuardCheck 160 71 302 resFam11_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_32_check :
    resFam11_32 = resFamRow 11 32 ∧ signedGuardCheck 160 71 302 resFam11_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_33_check :
    resFam11_33 = resFamRow 11 33 ∧ signedGuardCheck 160 71 302 resFam11_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_34_check :
    resFam11_34 = resFamRow 11 34 ∧ signedGuardCheck 160 71 302 resFam11_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_35_check :
    resFam11_35 = resFamRow 11 35 ∧ signedGuardCheck 160 71 302 resFam11_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_36_check :
    resFam11_36 = resFamRow 11 36 ∧ signedGuardCheck 160 71 302 resFam11_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_37_check :
    resFam11_37 = resFamRow 11 37 ∧ signedGuardCheck 160 71 302 resFam11_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_38_check :
    resFam11_38 = resFamRow 11 38 ∧ signedGuardCheck 160 71 302 resFam11_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_39_check :
    resFam11_39 = resFamRow 11 39 ∧ signedGuardCheck 160 71 302 resFam11_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_40_check :
    resFam11_40 = resFamRow 11 40 ∧ signedGuardCheck 160 71 302 resFam11_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_41_check :
    resFam11_41 = resFamRow 11 41 ∧ signedGuardCheck 160 71 302 resFam11_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_42_check :
    resFam11_42 = resFamRow 11 42 ∧ signedGuardCheck 160 71 302 resFam11_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_43_check :
    resFam11_43 = resFamRow 11 43 ∧ signedGuardCheck 160 71 302 resFam11_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_44_check :
    resFam11_44 = resFamRow 11 44 ∧ signedGuardCheck 160 71 302 resFam11_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_45_check :
    resFam11_45 = resFamRow 11 45 ∧ signedGuardCheck 160 71 302 resFam11_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_46_check :
    resFam11_46 = resFamRow 11 46 ∧ signedGuardCheck 160 71 302 resFam11_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_47_check :
    resFam11_47 = resFamRow 11 47 ∧ signedGuardCheck 160 71 302 resFam11_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_48_check :
    resFam11_48 = resFamRow 11 48 ∧ signedGuardCheck 160 71 302 resFam11_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_49_check :
    resFam11_49 = resFamRow 11 49 ∧ signedGuardCheck 160 71 302 resFam11_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_50_check :
    resFam11_50 = resFamRow 11 50 ∧ signedGuardCheck 160 71 302 resFam11_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_51_check :
    resFam11_51 = resFamRow 11 51 ∧ signedGuardCheck 160 71 302 resFam11_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_52_check :
    resFam11_52 = resFamRow 11 52 ∧ signedGuardCheck 160 71 302 resFam11_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_53_check :
    resFam11_53 = resFamRow 11 53 ∧ signedGuardCheck 160 71 302 resFam11_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_54_check :
    resFam11_54 = resFamRow 11 54 ∧ signedGuardCheck 160 71 302 resFam11_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_55_check :
    resFam11_55 = resFamRow 11 55 ∧ signedGuardCheck 160 71 302 resFam11_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_56_check :
    resFam11_56 = resFamRow 11 56 ∧ signedGuardCheck 160 71 302 resFam11_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_57_check :
    resFam11_57 = resFamRow 11 57 ∧ signedGuardCheck 160 71 302 resFam11_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_58_check :
    resFam11_58 = resFamRow 11 58 ∧ signedGuardCheck 160 71 302 resFam11_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_59_check :
    resFam11_59 = resFamRow 11 59 ∧ signedGuardCheck 160 71 302 resFam11_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_60_check :
    resFam11_60 = resFamRow 11 60 ∧ signedGuardCheck 160 71 302 resFam11_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_61_check :
    resFam11_61 = resFamRow 11 61 ∧ signedGuardCheck 160 71 302 resFam11_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_62_check :
    resFam11_62 = resFamRow 11 62 ∧ signedGuardCheck 160 71 302 resFam11_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_63_check :
    resFam11_63 = resFamRow 11 63 ∧ signedGuardCheck 160 71 302 resFam11_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_64_check :
    resFam11_64 = resFamRow 11 64 ∧ signedGuardCheck 160 71 302 resFam11_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_65_check :
    resFam11_65 = resFamRow 11 65 ∧ signedGuardCheck 160 71 302 resFam11_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_66_check :
    resFam11_66 = resFamRow 11 66 ∧ signedGuardCheck 160 71 302 resFam11_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_67_check :
    resFam11_67 = resFamRow 11 67 ∧ signedGuardCheck 160 71 302 resFam11_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_68_check :
    resFam11_68 = resFamRow 11 68 ∧ signedGuardCheck 160 71 302 resFam11_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_69_check :
    resFam11_69 = resFamRow 11 69 ∧ signedGuardCheck 160 71 302 resFam11_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_70_check :
    resFam11_70 = resFamRow 11 70 ∧ signedGuardCheck 160 71 302 resFam11_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_71_check :
    resFam11_71 = resFamRow 11 71 ∧ signedGuardCheck 160 71 302 resFam11_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_72_check :
    resFam11_72 = resFamRow 11 72 ∧ signedGuardCheck 160 71 302 resFam11_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_73_check :
    resFam11_73 = resFamRow 11 73 ∧ signedGuardCheck 160 71 302 resFam11_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_74_check :
    resFam11_74 = resFamRow 11 74 ∧ signedGuardCheck 160 71 302 resFam11_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
