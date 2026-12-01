/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily15
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 15, indices 0 to 74

Every stored row of family `15` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_0_check :
    resFam15_0 = resFamRow 15 0 ∧ signedGuardCheck 160 71 301 resFam15_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_1_check :
    resFam15_1 = resFamRow 15 1 ∧ signedGuardCheck 160 71 301 resFam15_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_2_check :
    resFam15_2 = resFamRow 15 2 ∧ signedGuardCheck 160 71 301 resFam15_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_3_check :
    resFam15_3 = resFamRow 15 3 ∧ signedGuardCheck 160 71 301 resFam15_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_4_check :
    resFam15_4 = resFamRow 15 4 ∧ signedGuardCheck 160 71 301 resFam15_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_5_check :
    resFam15_5 = resFamRow 15 5 ∧ signedGuardCheck 160 71 301 resFam15_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_6_check :
    resFam15_6 = resFamRow 15 6 ∧ signedGuardCheck 160 71 301 resFam15_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_7_check :
    resFam15_7 = resFamRow 15 7 ∧ signedGuardCheck 160 71 301 resFam15_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_8_check :
    resFam15_8 = resFamRow 15 8 ∧ signedGuardCheck 160 71 301 resFam15_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_9_check :
    resFam15_9 = resFamRow 15 9 ∧ signedGuardCheck 160 71 301 resFam15_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_10_check :
    resFam15_10 = resFamRow 15 10 ∧ signedGuardCheck 160 71 301 resFam15_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_11_check :
    resFam15_11 = resFamRow 15 11 ∧ signedGuardCheck 160 71 301 resFam15_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_12_check :
    resFam15_12 = resFamRow 15 12 ∧ signedGuardCheck 160 71 301 resFam15_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_13_check :
    resFam15_13 = resFamRow 15 13 ∧ signedGuardCheck 160 71 301 resFam15_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_14_check :
    resFam15_14 = resFamRow 15 14 ∧ signedGuardCheck 160 71 301 resFam15_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_15_check :
    resFam15_15 = resFamRow 15 15 ∧ signedGuardCheck 160 71 301 resFam15_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_16_check :
    resFam15_16 = resFamRow 15 16 ∧ signedGuardCheck 160 71 301 resFam15_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_17_check :
    resFam15_17 = resFamRow 15 17 ∧ signedGuardCheck 160 71 301 resFam15_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_18_check :
    resFam15_18 = resFamRow 15 18 ∧ signedGuardCheck 160 71 301 resFam15_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_19_check :
    resFam15_19 = resFamRow 15 19 ∧ signedGuardCheck 160 71 301 resFam15_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_20_check :
    resFam15_20 = resFamRow 15 20 ∧ signedGuardCheck 160 71 301 resFam15_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_21_check :
    resFam15_21 = resFamRow 15 21 ∧ signedGuardCheck 160 71 301 resFam15_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_22_check :
    resFam15_22 = resFamRow 15 22 ∧ signedGuardCheck 160 71 301 resFam15_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_23_check :
    resFam15_23 = resFamRow 15 23 ∧ signedGuardCheck 160 71 301 resFam15_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_24_check :
    resFam15_24 = resFamRow 15 24 ∧ signedGuardCheck 160 71 301 resFam15_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_25_check :
    resFam15_25 = resFamRow 15 25 ∧ signedGuardCheck 160 71 301 resFam15_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_26_check :
    resFam15_26 = resFamRow 15 26 ∧ signedGuardCheck 160 71 301 resFam15_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_27_check :
    resFam15_27 = resFamRow 15 27 ∧ signedGuardCheck 160 71 301 resFam15_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_28_check :
    resFam15_28 = resFamRow 15 28 ∧ signedGuardCheck 160 71 301 resFam15_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_29_check :
    resFam15_29 = resFamRow 15 29 ∧ signedGuardCheck 160 71 301 resFam15_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_30_check :
    resFam15_30 = resFamRow 15 30 ∧ signedGuardCheck 160 71 301 resFam15_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_31_check :
    resFam15_31 = resFamRow 15 31 ∧ signedGuardCheck 160 71 301 resFam15_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_32_check :
    resFam15_32 = resFamRow 15 32 ∧ signedGuardCheck 160 71 301 resFam15_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_33_check :
    resFam15_33 = resFamRow 15 33 ∧ signedGuardCheck 160 71 301 resFam15_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_34_check :
    resFam15_34 = resFamRow 15 34 ∧ signedGuardCheck 160 71 301 resFam15_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_35_check :
    resFam15_35 = resFamRow 15 35 ∧ signedGuardCheck 160 71 301 resFam15_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_36_check :
    resFam15_36 = resFamRow 15 36 ∧ signedGuardCheck 160 71 301 resFam15_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_37_check :
    resFam15_37 = resFamRow 15 37 ∧ signedGuardCheck 160 71 301 resFam15_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_38_check :
    resFam15_38 = resFamRow 15 38 ∧ signedGuardCheck 160 71 301 resFam15_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_39_check :
    resFam15_39 = resFamRow 15 39 ∧ signedGuardCheck 160 71 301 resFam15_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_40_check :
    resFam15_40 = resFamRow 15 40 ∧ signedGuardCheck 160 71 301 resFam15_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_41_check :
    resFam15_41 = resFamRow 15 41 ∧ signedGuardCheck 160 71 301 resFam15_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_42_check :
    resFam15_42 = resFamRow 15 42 ∧ signedGuardCheck 160 71 301 resFam15_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_43_check :
    resFam15_43 = resFamRow 15 43 ∧ signedGuardCheck 160 71 301 resFam15_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_44_check :
    resFam15_44 = resFamRow 15 44 ∧ signedGuardCheck 160 71 301 resFam15_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_45_check :
    resFam15_45 = resFamRow 15 45 ∧ signedGuardCheck 160 71 301 resFam15_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_46_check :
    resFam15_46 = resFamRow 15 46 ∧ signedGuardCheck 160 71 301 resFam15_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_47_check :
    resFam15_47 = resFamRow 15 47 ∧ signedGuardCheck 160 71 301 resFam15_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_48_check :
    resFam15_48 = resFamRow 15 48 ∧ signedGuardCheck 160 71 301 resFam15_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_49_check :
    resFam15_49 = resFamRow 15 49 ∧ signedGuardCheck 160 71 301 resFam15_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_50_check :
    resFam15_50 = resFamRow 15 50 ∧ signedGuardCheck 160 71 301 resFam15_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_51_check :
    resFam15_51 = resFamRow 15 51 ∧ signedGuardCheck 160 71 301 resFam15_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_52_check :
    resFam15_52 = resFamRow 15 52 ∧ signedGuardCheck 160 71 301 resFam15_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_53_check :
    resFam15_53 = resFamRow 15 53 ∧ signedGuardCheck 160 71 301 resFam15_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_54_check :
    resFam15_54 = resFamRow 15 54 ∧ signedGuardCheck 160 71 301 resFam15_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_55_check :
    resFam15_55 = resFamRow 15 55 ∧ signedGuardCheck 160 71 301 resFam15_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_56_check :
    resFam15_56 = resFamRow 15 56 ∧ signedGuardCheck 160 71 301 resFam15_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_57_check :
    resFam15_57 = resFamRow 15 57 ∧ signedGuardCheck 160 71 301 resFam15_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_58_check :
    resFam15_58 = resFamRow 15 58 ∧ signedGuardCheck 160 71 301 resFam15_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_59_check :
    resFam15_59 = resFamRow 15 59 ∧ signedGuardCheck 160 71 301 resFam15_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_60_check :
    resFam15_60 = resFamRow 15 60 ∧ signedGuardCheck 160 71 301 resFam15_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_61_check :
    resFam15_61 = resFamRow 15 61 ∧ signedGuardCheck 160 71 301 resFam15_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_62_check :
    resFam15_62 = resFamRow 15 62 ∧ signedGuardCheck 160 71 301 resFam15_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_63_check :
    resFam15_63 = resFamRow 15 63 ∧ signedGuardCheck 160 71 301 resFam15_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_64_check :
    resFam15_64 = resFamRow 15 64 ∧ signedGuardCheck 160 71 301 resFam15_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_65_check :
    resFam15_65 = resFamRow 15 65 ∧ signedGuardCheck 160 71 301 resFam15_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_66_check :
    resFam15_66 = resFamRow 15 66 ∧ signedGuardCheck 160 71 301 resFam15_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_67_check :
    resFam15_67 = resFamRow 15 67 ∧ signedGuardCheck 160 71 301 resFam15_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_68_check :
    resFam15_68 = resFamRow 15 68 ∧ signedGuardCheck 160 71 301 resFam15_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_69_check :
    resFam15_69 = resFamRow 15 69 ∧ signedGuardCheck 160 71 301 resFam15_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_70_check :
    resFam15_70 = resFamRow 15 70 ∧ signedGuardCheck 160 71 301 resFam15_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_71_check :
    resFam15_71 = resFamRow 15 71 ∧ signedGuardCheck 160 71 301 resFam15_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_72_check :
    resFam15_72 = resFamRow 15 72 ∧ signedGuardCheck 160 71 301 resFam15_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_73_check :
    resFam15_73 = resFamRow 15 73 ∧ signedGuardCheck 160 71 301 resFam15_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_74_check :
    resFam15_74 = resFamRow 15 74 ∧ signedGuardCheck 160 71 301 resFam15_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
