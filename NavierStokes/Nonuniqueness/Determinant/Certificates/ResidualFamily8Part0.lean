/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily8
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 8, indices 0 to 74

Every stored row of family `8` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_0_check :
    resFam8_0 = resFamRow 8 0 ∧ signedGuardCheck 160 71 301 resFam8_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_1_check :
    resFam8_1 = resFamRow 8 1 ∧ signedGuardCheck 160 71 301 resFam8_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_2_check :
    resFam8_2 = resFamRow 8 2 ∧ signedGuardCheck 160 71 301 resFam8_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_3_check :
    resFam8_3 = resFamRow 8 3 ∧ signedGuardCheck 160 71 301 resFam8_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_4_check :
    resFam8_4 = resFamRow 8 4 ∧ signedGuardCheck 160 71 301 resFam8_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_5_check :
    resFam8_5 = resFamRow 8 5 ∧ signedGuardCheck 160 71 301 resFam8_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_6_check :
    resFam8_6 = resFamRow 8 6 ∧ signedGuardCheck 160 71 301 resFam8_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_7_check :
    resFam8_7 = resFamRow 8 7 ∧ signedGuardCheck 160 71 301 resFam8_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_8_check :
    resFam8_8 = resFamRow 8 8 ∧ signedGuardCheck 160 71 301 resFam8_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_9_check :
    resFam8_9 = resFamRow 8 9 ∧ signedGuardCheck 160 71 301 resFam8_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_10_check :
    resFam8_10 = resFamRow 8 10 ∧ signedGuardCheck 160 71 301 resFam8_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_11_check :
    resFam8_11 = resFamRow 8 11 ∧ signedGuardCheck 160 71 301 resFam8_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_12_check :
    resFam8_12 = resFamRow 8 12 ∧ signedGuardCheck 160 71 301 resFam8_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_13_check :
    resFam8_13 = resFamRow 8 13 ∧ signedGuardCheck 160 71 301 resFam8_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_14_check :
    resFam8_14 = resFamRow 8 14 ∧ signedGuardCheck 160 71 301 resFam8_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_15_check :
    resFam8_15 = resFamRow 8 15 ∧ signedGuardCheck 160 71 301 resFam8_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_16_check :
    resFam8_16 = resFamRow 8 16 ∧ signedGuardCheck 160 71 301 resFam8_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_17_check :
    resFam8_17 = resFamRow 8 17 ∧ signedGuardCheck 160 71 301 resFam8_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_18_check :
    resFam8_18 = resFamRow 8 18 ∧ signedGuardCheck 160 71 301 resFam8_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_19_check :
    resFam8_19 = resFamRow 8 19 ∧ signedGuardCheck 160 71 301 resFam8_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_20_check :
    resFam8_20 = resFamRow 8 20 ∧ signedGuardCheck 160 71 301 resFam8_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_21_check :
    resFam8_21 = resFamRow 8 21 ∧ signedGuardCheck 160 71 301 resFam8_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_22_check :
    resFam8_22 = resFamRow 8 22 ∧ signedGuardCheck 160 71 301 resFam8_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_23_check :
    resFam8_23 = resFamRow 8 23 ∧ signedGuardCheck 160 71 301 resFam8_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_24_check :
    resFam8_24 = resFamRow 8 24 ∧ signedGuardCheck 160 71 301 resFam8_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_25_check :
    resFam8_25 = resFamRow 8 25 ∧ signedGuardCheck 160 71 301 resFam8_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_26_check :
    resFam8_26 = resFamRow 8 26 ∧ signedGuardCheck 160 71 301 resFam8_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_27_check :
    resFam8_27 = resFamRow 8 27 ∧ signedGuardCheck 160 71 301 resFam8_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_28_check :
    resFam8_28 = resFamRow 8 28 ∧ signedGuardCheck 160 71 301 resFam8_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_29_check :
    resFam8_29 = resFamRow 8 29 ∧ signedGuardCheck 160 71 301 resFam8_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_30_check :
    resFam8_30 = resFamRow 8 30 ∧ signedGuardCheck 160 71 301 resFam8_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_31_check :
    resFam8_31 = resFamRow 8 31 ∧ signedGuardCheck 160 71 301 resFam8_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_32_check :
    resFam8_32 = resFamRow 8 32 ∧ signedGuardCheck 160 71 301 resFam8_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_33_check :
    resFam8_33 = resFamRow 8 33 ∧ signedGuardCheck 160 71 301 resFam8_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_34_check :
    resFam8_34 = resFamRow 8 34 ∧ signedGuardCheck 160 71 301 resFam8_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_35_check :
    resFam8_35 = resFamRow 8 35 ∧ signedGuardCheck 160 71 301 resFam8_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_36_check :
    resFam8_36 = resFamRow 8 36 ∧ signedGuardCheck 160 71 301 resFam8_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_37_check :
    resFam8_37 = resFamRow 8 37 ∧ signedGuardCheck 160 71 301 resFam8_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_38_check :
    resFam8_38 = resFamRow 8 38 ∧ signedGuardCheck 160 71 301 resFam8_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_39_check :
    resFam8_39 = resFamRow 8 39 ∧ signedGuardCheck 160 71 301 resFam8_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_40_check :
    resFam8_40 = resFamRow 8 40 ∧ signedGuardCheck 160 71 301 resFam8_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_41_check :
    resFam8_41 = resFamRow 8 41 ∧ signedGuardCheck 160 71 301 resFam8_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_42_check :
    resFam8_42 = resFamRow 8 42 ∧ signedGuardCheck 160 71 301 resFam8_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_43_check :
    resFam8_43 = resFamRow 8 43 ∧ signedGuardCheck 160 71 301 resFam8_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_44_check :
    resFam8_44 = resFamRow 8 44 ∧ signedGuardCheck 160 71 301 resFam8_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_45_check :
    resFam8_45 = resFamRow 8 45 ∧ signedGuardCheck 160 71 301 resFam8_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_46_check :
    resFam8_46 = resFamRow 8 46 ∧ signedGuardCheck 160 71 301 resFam8_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_47_check :
    resFam8_47 = resFamRow 8 47 ∧ signedGuardCheck 160 71 301 resFam8_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_48_check :
    resFam8_48 = resFamRow 8 48 ∧ signedGuardCheck 160 71 301 resFam8_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_49_check :
    resFam8_49 = resFamRow 8 49 ∧ signedGuardCheck 160 71 301 resFam8_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_50_check :
    resFam8_50 = resFamRow 8 50 ∧ signedGuardCheck 160 71 301 resFam8_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_51_check :
    resFam8_51 = resFamRow 8 51 ∧ signedGuardCheck 160 71 301 resFam8_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_52_check :
    resFam8_52 = resFamRow 8 52 ∧ signedGuardCheck 160 71 301 resFam8_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_53_check :
    resFam8_53 = resFamRow 8 53 ∧ signedGuardCheck 160 71 301 resFam8_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_54_check :
    resFam8_54 = resFamRow 8 54 ∧ signedGuardCheck 160 71 301 resFam8_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_55_check :
    resFam8_55 = resFamRow 8 55 ∧ signedGuardCheck 160 71 301 resFam8_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_56_check :
    resFam8_56 = resFamRow 8 56 ∧ signedGuardCheck 160 71 301 resFam8_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_57_check :
    resFam8_57 = resFamRow 8 57 ∧ signedGuardCheck 160 71 301 resFam8_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_58_check :
    resFam8_58 = resFamRow 8 58 ∧ signedGuardCheck 160 71 301 resFam8_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_59_check :
    resFam8_59 = resFamRow 8 59 ∧ signedGuardCheck 160 71 301 resFam8_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_60_check :
    resFam8_60 = resFamRow 8 60 ∧ signedGuardCheck 160 71 301 resFam8_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_61_check :
    resFam8_61 = resFamRow 8 61 ∧ signedGuardCheck 160 71 301 resFam8_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_62_check :
    resFam8_62 = resFamRow 8 62 ∧ signedGuardCheck 160 71 301 resFam8_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_63_check :
    resFam8_63 = resFamRow 8 63 ∧ signedGuardCheck 160 71 301 resFam8_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_64_check :
    resFam8_64 = resFamRow 8 64 ∧ signedGuardCheck 160 71 301 resFam8_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_65_check :
    resFam8_65 = resFamRow 8 65 ∧ signedGuardCheck 160 71 301 resFam8_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_66_check :
    resFam8_66 = resFamRow 8 66 ∧ signedGuardCheck 160 71 301 resFam8_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_67_check :
    resFam8_67 = resFamRow 8 67 ∧ signedGuardCheck 160 71 301 resFam8_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_68_check :
    resFam8_68 = resFamRow 8 68 ∧ signedGuardCheck 160 71 301 resFam8_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_69_check :
    resFam8_69 = resFamRow 8 69 ∧ signedGuardCheck 160 71 301 resFam8_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_70_check :
    resFam8_70 = resFamRow 8 70 ∧ signedGuardCheck 160 71 301 resFam8_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_71_check :
    resFam8_71 = resFamRow 8 71 ∧ signedGuardCheck 160 71 301 resFam8_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_72_check :
    resFam8_72 = resFamRow 8 72 ∧ signedGuardCheck 160 71 301 resFam8_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_73_check :
    resFam8_73 = resFamRow 8 73 ∧ signedGuardCheck 160 71 301 resFam8_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_74_check :
    resFam8_74 = resFamRow 8 74 ∧ signedGuardCheck 160 71 301 resFam8_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
