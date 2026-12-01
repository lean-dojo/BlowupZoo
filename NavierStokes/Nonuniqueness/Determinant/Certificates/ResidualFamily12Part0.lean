/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily12
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 12, indices 0 to 74

Every stored row of family `12` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_0_check :
    resFam12_0 = resFamRow 12 0 ∧ signedGuardCheck 160 71 302 resFam12_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_1_check :
    resFam12_1 = resFamRow 12 1 ∧ signedGuardCheck 160 71 302 resFam12_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_2_check :
    resFam12_2 = resFamRow 12 2 ∧ signedGuardCheck 160 71 302 resFam12_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_3_check :
    resFam12_3 = resFamRow 12 3 ∧ signedGuardCheck 160 71 302 resFam12_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_4_check :
    resFam12_4 = resFamRow 12 4 ∧ signedGuardCheck 160 71 302 resFam12_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_5_check :
    resFam12_5 = resFamRow 12 5 ∧ signedGuardCheck 160 71 302 resFam12_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_6_check :
    resFam12_6 = resFamRow 12 6 ∧ signedGuardCheck 160 71 302 resFam12_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_7_check :
    resFam12_7 = resFamRow 12 7 ∧ signedGuardCheck 160 71 302 resFam12_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_8_check :
    resFam12_8 = resFamRow 12 8 ∧ signedGuardCheck 160 71 302 resFam12_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_9_check :
    resFam12_9 = resFamRow 12 9 ∧ signedGuardCheck 160 71 302 resFam12_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_10_check :
    resFam12_10 = resFamRow 12 10 ∧ signedGuardCheck 160 71 302 resFam12_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_11_check :
    resFam12_11 = resFamRow 12 11 ∧ signedGuardCheck 160 71 302 resFam12_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_12_check :
    resFam12_12 = resFamRow 12 12 ∧ signedGuardCheck 160 71 302 resFam12_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_13_check :
    resFam12_13 = resFamRow 12 13 ∧ signedGuardCheck 160 71 302 resFam12_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_14_check :
    resFam12_14 = resFamRow 12 14 ∧ signedGuardCheck 160 71 302 resFam12_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_15_check :
    resFam12_15 = resFamRow 12 15 ∧ signedGuardCheck 160 71 302 resFam12_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_16_check :
    resFam12_16 = resFamRow 12 16 ∧ signedGuardCheck 160 71 302 resFam12_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_17_check :
    resFam12_17 = resFamRow 12 17 ∧ signedGuardCheck 160 71 302 resFam12_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_18_check :
    resFam12_18 = resFamRow 12 18 ∧ signedGuardCheck 160 71 302 resFam12_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_19_check :
    resFam12_19 = resFamRow 12 19 ∧ signedGuardCheck 160 71 302 resFam12_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_20_check :
    resFam12_20 = resFamRow 12 20 ∧ signedGuardCheck 160 71 302 resFam12_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_21_check :
    resFam12_21 = resFamRow 12 21 ∧ signedGuardCheck 160 71 302 resFam12_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_22_check :
    resFam12_22 = resFamRow 12 22 ∧ signedGuardCheck 160 71 302 resFam12_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_23_check :
    resFam12_23 = resFamRow 12 23 ∧ signedGuardCheck 160 71 302 resFam12_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_24_check :
    resFam12_24 = resFamRow 12 24 ∧ signedGuardCheck 160 71 302 resFam12_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_25_check :
    resFam12_25 = resFamRow 12 25 ∧ signedGuardCheck 160 71 302 resFam12_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_26_check :
    resFam12_26 = resFamRow 12 26 ∧ signedGuardCheck 160 71 302 resFam12_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_27_check :
    resFam12_27 = resFamRow 12 27 ∧ signedGuardCheck 160 71 302 resFam12_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_28_check :
    resFam12_28 = resFamRow 12 28 ∧ signedGuardCheck 160 71 302 resFam12_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_29_check :
    resFam12_29 = resFamRow 12 29 ∧ signedGuardCheck 160 71 302 resFam12_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_30_check :
    resFam12_30 = resFamRow 12 30 ∧ signedGuardCheck 160 71 302 resFam12_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_31_check :
    resFam12_31 = resFamRow 12 31 ∧ signedGuardCheck 160 71 302 resFam12_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_32_check :
    resFam12_32 = resFamRow 12 32 ∧ signedGuardCheck 160 71 302 resFam12_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_33_check :
    resFam12_33 = resFamRow 12 33 ∧ signedGuardCheck 160 71 302 resFam12_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_34_check :
    resFam12_34 = resFamRow 12 34 ∧ signedGuardCheck 160 71 302 resFam12_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_35_check :
    resFam12_35 = resFamRow 12 35 ∧ signedGuardCheck 160 71 302 resFam12_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_36_check :
    resFam12_36 = resFamRow 12 36 ∧ signedGuardCheck 160 71 302 resFam12_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_37_check :
    resFam12_37 = resFamRow 12 37 ∧ signedGuardCheck 160 71 302 resFam12_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_38_check :
    resFam12_38 = resFamRow 12 38 ∧ signedGuardCheck 160 71 302 resFam12_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_39_check :
    resFam12_39 = resFamRow 12 39 ∧ signedGuardCheck 160 71 302 resFam12_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_40_check :
    resFam12_40 = resFamRow 12 40 ∧ signedGuardCheck 160 71 302 resFam12_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_41_check :
    resFam12_41 = resFamRow 12 41 ∧ signedGuardCheck 160 71 302 resFam12_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_42_check :
    resFam12_42 = resFamRow 12 42 ∧ signedGuardCheck 160 71 302 resFam12_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_43_check :
    resFam12_43 = resFamRow 12 43 ∧ signedGuardCheck 160 71 302 resFam12_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_44_check :
    resFam12_44 = resFamRow 12 44 ∧ signedGuardCheck 160 71 302 resFam12_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_45_check :
    resFam12_45 = resFamRow 12 45 ∧ signedGuardCheck 160 71 302 resFam12_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_46_check :
    resFam12_46 = resFamRow 12 46 ∧ signedGuardCheck 160 71 302 resFam12_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_47_check :
    resFam12_47 = resFamRow 12 47 ∧ signedGuardCheck 160 71 302 resFam12_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_48_check :
    resFam12_48 = resFamRow 12 48 ∧ signedGuardCheck 160 71 302 resFam12_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_49_check :
    resFam12_49 = resFamRow 12 49 ∧ signedGuardCheck 160 71 302 resFam12_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_50_check :
    resFam12_50 = resFamRow 12 50 ∧ signedGuardCheck 160 71 302 resFam12_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_51_check :
    resFam12_51 = resFamRow 12 51 ∧ signedGuardCheck 160 71 302 resFam12_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_52_check :
    resFam12_52 = resFamRow 12 52 ∧ signedGuardCheck 160 71 302 resFam12_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_53_check :
    resFam12_53 = resFamRow 12 53 ∧ signedGuardCheck 160 71 302 resFam12_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_54_check :
    resFam12_54 = resFamRow 12 54 ∧ signedGuardCheck 160 71 302 resFam12_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_55_check :
    resFam12_55 = resFamRow 12 55 ∧ signedGuardCheck 160 71 302 resFam12_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_56_check :
    resFam12_56 = resFamRow 12 56 ∧ signedGuardCheck 160 71 302 resFam12_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_57_check :
    resFam12_57 = resFamRow 12 57 ∧ signedGuardCheck 160 71 302 resFam12_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_58_check :
    resFam12_58 = resFamRow 12 58 ∧ signedGuardCheck 160 71 302 resFam12_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_59_check :
    resFam12_59 = resFamRow 12 59 ∧ signedGuardCheck 160 71 302 resFam12_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_60_check :
    resFam12_60 = resFamRow 12 60 ∧ signedGuardCheck 160 71 302 resFam12_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_61_check :
    resFam12_61 = resFamRow 12 61 ∧ signedGuardCheck 160 71 302 resFam12_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_62_check :
    resFam12_62 = resFamRow 12 62 ∧ signedGuardCheck 160 71 302 resFam12_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_63_check :
    resFam12_63 = resFamRow 12 63 ∧ signedGuardCheck 160 71 302 resFam12_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_64_check :
    resFam12_64 = resFamRow 12 64 ∧ signedGuardCheck 160 71 302 resFam12_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_65_check :
    resFam12_65 = resFamRow 12 65 ∧ signedGuardCheck 160 71 302 resFam12_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_66_check :
    resFam12_66 = resFamRow 12 66 ∧ signedGuardCheck 160 71 302 resFam12_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_67_check :
    resFam12_67 = resFamRow 12 67 ∧ signedGuardCheck 160 71 302 resFam12_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_68_check :
    resFam12_68 = resFamRow 12 68 ∧ signedGuardCheck 160 71 302 resFam12_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_69_check :
    resFam12_69 = resFamRow 12 69 ∧ signedGuardCheck 160 71 302 resFam12_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_70_check :
    resFam12_70 = resFamRow 12 70 ∧ signedGuardCheck 160 71 302 resFam12_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_71_check :
    resFam12_71 = resFamRow 12 71 ∧ signedGuardCheck 160 71 302 resFam12_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_72_check :
    resFam12_72 = resFamRow 12 72 ∧ signedGuardCheck 160 71 302 resFam12_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_73_check :
    resFam12_73 = resFamRow 12 73 ∧ signedGuardCheck 160 71 302 resFam12_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_74_check :
    resFam12_74 = resFamRow 12 74 ∧ signedGuardCheck 160 71 302 resFam12_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
