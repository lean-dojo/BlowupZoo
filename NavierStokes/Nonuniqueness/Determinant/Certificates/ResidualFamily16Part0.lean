/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily16
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 16, indices 0 to 74

Every stored row of family `16` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_0_check :
    resFam16_0 = resFamRow 16 0 ∧ signedGuardCheck 160 71 301 resFam16_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_1_check :
    resFam16_1 = resFamRow 16 1 ∧ signedGuardCheck 160 71 301 resFam16_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_2_check :
    resFam16_2 = resFamRow 16 2 ∧ signedGuardCheck 160 71 301 resFam16_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_3_check :
    resFam16_3 = resFamRow 16 3 ∧ signedGuardCheck 160 71 301 resFam16_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_4_check :
    resFam16_4 = resFamRow 16 4 ∧ signedGuardCheck 160 71 301 resFam16_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_5_check :
    resFam16_5 = resFamRow 16 5 ∧ signedGuardCheck 160 71 301 resFam16_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_6_check :
    resFam16_6 = resFamRow 16 6 ∧ signedGuardCheck 160 71 301 resFam16_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_7_check :
    resFam16_7 = resFamRow 16 7 ∧ signedGuardCheck 160 71 301 resFam16_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_8_check :
    resFam16_8 = resFamRow 16 8 ∧ signedGuardCheck 160 71 301 resFam16_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_9_check :
    resFam16_9 = resFamRow 16 9 ∧ signedGuardCheck 160 71 301 resFam16_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_10_check :
    resFam16_10 = resFamRow 16 10 ∧ signedGuardCheck 160 71 301 resFam16_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_11_check :
    resFam16_11 = resFamRow 16 11 ∧ signedGuardCheck 160 71 301 resFam16_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_12_check :
    resFam16_12 = resFamRow 16 12 ∧ signedGuardCheck 160 71 301 resFam16_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_13_check :
    resFam16_13 = resFamRow 16 13 ∧ signedGuardCheck 160 71 301 resFam16_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_14_check :
    resFam16_14 = resFamRow 16 14 ∧ signedGuardCheck 160 71 301 resFam16_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_15_check :
    resFam16_15 = resFamRow 16 15 ∧ signedGuardCheck 160 71 301 resFam16_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_16_check :
    resFam16_16 = resFamRow 16 16 ∧ signedGuardCheck 160 71 301 resFam16_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_17_check :
    resFam16_17 = resFamRow 16 17 ∧ signedGuardCheck 160 71 301 resFam16_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_18_check :
    resFam16_18 = resFamRow 16 18 ∧ signedGuardCheck 160 71 301 resFam16_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_19_check :
    resFam16_19 = resFamRow 16 19 ∧ signedGuardCheck 160 71 301 resFam16_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_20_check :
    resFam16_20 = resFamRow 16 20 ∧ signedGuardCheck 160 71 301 resFam16_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_21_check :
    resFam16_21 = resFamRow 16 21 ∧ signedGuardCheck 160 71 301 resFam16_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_22_check :
    resFam16_22 = resFamRow 16 22 ∧ signedGuardCheck 160 71 301 resFam16_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_23_check :
    resFam16_23 = resFamRow 16 23 ∧ signedGuardCheck 160 71 301 resFam16_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_24_check :
    resFam16_24 = resFamRow 16 24 ∧ signedGuardCheck 160 71 301 resFam16_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_25_check :
    resFam16_25 = resFamRow 16 25 ∧ signedGuardCheck 160 71 301 resFam16_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_26_check :
    resFam16_26 = resFamRow 16 26 ∧ signedGuardCheck 160 71 301 resFam16_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_27_check :
    resFam16_27 = resFamRow 16 27 ∧ signedGuardCheck 160 71 301 resFam16_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_28_check :
    resFam16_28 = resFamRow 16 28 ∧ signedGuardCheck 160 71 301 resFam16_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_29_check :
    resFam16_29 = resFamRow 16 29 ∧ signedGuardCheck 160 71 301 resFam16_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_30_check :
    resFam16_30 = resFamRow 16 30 ∧ signedGuardCheck 160 71 301 resFam16_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_31_check :
    resFam16_31 = resFamRow 16 31 ∧ signedGuardCheck 160 71 301 resFam16_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_32_check :
    resFam16_32 = resFamRow 16 32 ∧ signedGuardCheck 160 71 301 resFam16_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_33_check :
    resFam16_33 = resFamRow 16 33 ∧ signedGuardCheck 160 71 301 resFam16_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_34_check :
    resFam16_34 = resFamRow 16 34 ∧ signedGuardCheck 160 71 301 resFam16_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_35_check :
    resFam16_35 = resFamRow 16 35 ∧ signedGuardCheck 160 71 301 resFam16_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_36_check :
    resFam16_36 = resFamRow 16 36 ∧ signedGuardCheck 160 71 301 resFam16_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_37_check :
    resFam16_37 = resFamRow 16 37 ∧ signedGuardCheck 160 71 301 resFam16_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_38_check :
    resFam16_38 = resFamRow 16 38 ∧ signedGuardCheck 160 71 301 resFam16_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_39_check :
    resFam16_39 = resFamRow 16 39 ∧ signedGuardCheck 160 71 301 resFam16_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_40_check :
    resFam16_40 = resFamRow 16 40 ∧ signedGuardCheck 160 71 301 resFam16_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_41_check :
    resFam16_41 = resFamRow 16 41 ∧ signedGuardCheck 160 71 301 resFam16_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_42_check :
    resFam16_42 = resFamRow 16 42 ∧ signedGuardCheck 160 71 301 resFam16_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_43_check :
    resFam16_43 = resFamRow 16 43 ∧ signedGuardCheck 160 71 301 resFam16_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_44_check :
    resFam16_44 = resFamRow 16 44 ∧ signedGuardCheck 160 71 301 resFam16_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_45_check :
    resFam16_45 = resFamRow 16 45 ∧ signedGuardCheck 160 71 301 resFam16_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_46_check :
    resFam16_46 = resFamRow 16 46 ∧ signedGuardCheck 160 71 301 resFam16_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_47_check :
    resFam16_47 = resFamRow 16 47 ∧ signedGuardCheck 160 71 301 resFam16_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_48_check :
    resFam16_48 = resFamRow 16 48 ∧ signedGuardCheck 160 71 301 resFam16_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_49_check :
    resFam16_49 = resFamRow 16 49 ∧ signedGuardCheck 160 71 301 resFam16_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_50_check :
    resFam16_50 = resFamRow 16 50 ∧ signedGuardCheck 160 71 301 resFam16_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_51_check :
    resFam16_51 = resFamRow 16 51 ∧ signedGuardCheck 160 71 301 resFam16_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_52_check :
    resFam16_52 = resFamRow 16 52 ∧ signedGuardCheck 160 71 301 resFam16_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_53_check :
    resFam16_53 = resFamRow 16 53 ∧ signedGuardCheck 160 71 301 resFam16_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_54_check :
    resFam16_54 = resFamRow 16 54 ∧ signedGuardCheck 160 71 301 resFam16_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_55_check :
    resFam16_55 = resFamRow 16 55 ∧ signedGuardCheck 160 71 301 resFam16_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_56_check :
    resFam16_56 = resFamRow 16 56 ∧ signedGuardCheck 160 71 301 resFam16_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_57_check :
    resFam16_57 = resFamRow 16 57 ∧ signedGuardCheck 160 71 301 resFam16_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_58_check :
    resFam16_58 = resFamRow 16 58 ∧ signedGuardCheck 160 71 301 resFam16_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_59_check :
    resFam16_59 = resFamRow 16 59 ∧ signedGuardCheck 160 71 301 resFam16_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_60_check :
    resFam16_60 = resFamRow 16 60 ∧ signedGuardCheck 160 71 301 resFam16_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_61_check :
    resFam16_61 = resFamRow 16 61 ∧ signedGuardCheck 160 71 301 resFam16_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_62_check :
    resFam16_62 = resFamRow 16 62 ∧ signedGuardCheck 160 71 301 resFam16_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_63_check :
    resFam16_63 = resFamRow 16 63 ∧ signedGuardCheck 160 71 301 resFam16_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_64_check :
    resFam16_64 = resFamRow 16 64 ∧ signedGuardCheck 160 71 301 resFam16_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_65_check :
    resFam16_65 = resFamRow 16 65 ∧ signedGuardCheck 160 71 301 resFam16_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_66_check :
    resFam16_66 = resFamRow 16 66 ∧ signedGuardCheck 160 71 301 resFam16_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_67_check :
    resFam16_67 = resFamRow 16 67 ∧ signedGuardCheck 160 71 301 resFam16_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_68_check :
    resFam16_68 = resFamRow 16 68 ∧ signedGuardCheck 160 71 301 resFam16_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_69_check :
    resFam16_69 = resFamRow 16 69 ∧ signedGuardCheck 160 71 301 resFam16_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_70_check :
    resFam16_70 = resFamRow 16 70 ∧ signedGuardCheck 160 71 301 resFam16_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_71_check :
    resFam16_71 = resFamRow 16 71 ∧ signedGuardCheck 160 71 301 resFam16_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_72_check :
    resFam16_72 = resFamRow 16 72 ∧ signedGuardCheck 160 71 301 resFam16_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_73_check :
    resFam16_73 = resFamRow 16 73 ∧ signedGuardCheck 160 71 301 resFam16_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_74_check :
    resFam16_74 = resFamRow 16 74 ∧ signedGuardCheck 160 71 301 resFam16_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
