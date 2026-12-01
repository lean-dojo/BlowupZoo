/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily5
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 5, indices 0 to 74

Every stored row of family `5` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 0` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_0_check :
    resFam5_0 = resFamRow 5 0 ∧ signedGuardCheck 160 71 302 resFam5_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 1` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_1_check :
    resFam5_1 = resFamRow 5 1 ∧ signedGuardCheck 160 71 302 resFam5_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 2` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_2_check :
    resFam5_2 = resFamRow 5 2 ∧ signedGuardCheck 160 71 302 resFam5_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 3` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_3_check :
    resFam5_3 = resFamRow 5 3 ∧ signedGuardCheck 160 71 302 resFam5_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 4` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_4_check :
    resFam5_4 = resFamRow 5 4 ∧ signedGuardCheck 160 71 302 resFam5_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 5` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_5_check :
    resFam5_5 = resFamRow 5 5 ∧ signedGuardCheck 160 71 302 resFam5_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 6` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_6_check :
    resFam5_6 = resFamRow 5 6 ∧ signedGuardCheck 160 71 302 resFam5_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 7` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_7_check :
    resFam5_7 = resFamRow 5 7 ∧ signedGuardCheck 160 71 302 resFam5_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 8` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_8_check :
    resFam5_8 = resFamRow 5 8 ∧ signedGuardCheck 160 71 302 resFam5_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 9` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_9_check :
    resFam5_9 = resFamRow 5 9 ∧ signedGuardCheck 160 71 302 resFam5_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 10` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_10_check :
    resFam5_10 = resFamRow 5 10 ∧ signedGuardCheck 160 71 302 resFam5_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 11` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_11_check :
    resFam5_11 = resFamRow 5 11 ∧ signedGuardCheck 160 71 302 resFam5_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 12` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_12_check :
    resFam5_12 = resFamRow 5 12 ∧ signedGuardCheck 160 71 302 resFam5_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 13` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_13_check :
    resFam5_13 = resFamRow 5 13 ∧ signedGuardCheck 160 71 302 resFam5_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 14` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_14_check :
    resFam5_14 = resFamRow 5 14 ∧ signedGuardCheck 160 71 302 resFam5_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 15` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_15_check :
    resFam5_15 = resFamRow 5 15 ∧ signedGuardCheck 160 71 302 resFam5_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 16` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_16_check :
    resFam5_16 = resFamRow 5 16 ∧ signedGuardCheck 160 71 302 resFam5_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 17` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_17_check :
    resFam5_17 = resFamRow 5 17 ∧ signedGuardCheck 160 71 302 resFam5_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 18` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_18_check :
    resFam5_18 = resFamRow 5 18 ∧ signedGuardCheck 160 71 302 resFam5_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 19` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_19_check :
    resFam5_19 = resFamRow 5 19 ∧ signedGuardCheck 160 71 302 resFam5_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 20` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_20_check :
    resFam5_20 = resFamRow 5 20 ∧ signedGuardCheck 160 71 302 resFam5_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 21` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_21_check :
    resFam5_21 = resFamRow 5 21 ∧ signedGuardCheck 160 71 302 resFam5_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 22` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_22_check :
    resFam5_22 = resFamRow 5 22 ∧ signedGuardCheck 160 71 302 resFam5_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 23` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_23_check :
    resFam5_23 = resFamRow 5 23 ∧ signedGuardCheck 160 71 302 resFam5_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 24` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_24_check :
    resFam5_24 = resFamRow 5 24 ∧ signedGuardCheck 160 71 302 resFam5_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 25` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_25_check :
    resFam5_25 = resFamRow 5 25 ∧ signedGuardCheck 160 71 302 resFam5_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 26` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_26_check :
    resFam5_26 = resFamRow 5 26 ∧ signedGuardCheck 160 71 302 resFam5_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 27` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_27_check :
    resFam5_27 = resFamRow 5 27 ∧ signedGuardCheck 160 71 302 resFam5_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 28` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_28_check :
    resFam5_28 = resFamRow 5 28 ∧ signedGuardCheck 160 71 302 resFam5_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 29` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_29_check :
    resFam5_29 = resFamRow 5 29 ∧ signedGuardCheck 160 71 302 resFam5_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 30` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_30_check :
    resFam5_30 = resFamRow 5 30 ∧ signedGuardCheck 160 71 302 resFam5_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 31` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_31_check :
    resFam5_31 = resFamRow 5 31 ∧ signedGuardCheck 160 71 302 resFam5_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 32` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_32_check :
    resFam5_32 = resFamRow 5 32 ∧ signedGuardCheck 160 71 302 resFam5_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 33` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_33_check :
    resFam5_33 = resFamRow 5 33 ∧ signedGuardCheck 160 71 302 resFam5_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 34` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_34_check :
    resFam5_34 = resFamRow 5 34 ∧ signedGuardCheck 160 71 302 resFam5_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 35` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_35_check :
    resFam5_35 = resFamRow 5 35 ∧ signedGuardCheck 160 71 302 resFam5_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 36` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_36_check :
    resFam5_36 = resFamRow 5 36 ∧ signedGuardCheck 160 71 302 resFam5_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 37` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_37_check :
    resFam5_37 = resFamRow 5 37 ∧ signedGuardCheck 160 71 302 resFam5_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 38` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_38_check :
    resFam5_38 = resFamRow 5 38 ∧ signedGuardCheck 160 71 302 resFam5_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 39` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_39_check :
    resFam5_39 = resFamRow 5 39 ∧ signedGuardCheck 160 71 302 resFam5_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 40` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_40_check :
    resFam5_40 = resFamRow 5 40 ∧ signedGuardCheck 160 71 302 resFam5_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 41` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_41_check :
    resFam5_41 = resFamRow 5 41 ∧ signedGuardCheck 160 71 302 resFam5_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 42` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_42_check :
    resFam5_42 = resFamRow 5 42 ∧ signedGuardCheck 160 71 302 resFam5_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 43` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_43_check :
    resFam5_43 = resFamRow 5 43 ∧ signedGuardCheck 160 71 302 resFam5_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 44` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_44_check :
    resFam5_44 = resFamRow 5 44 ∧ signedGuardCheck 160 71 302 resFam5_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 45` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_45_check :
    resFam5_45 = resFamRow 5 45 ∧ signedGuardCheck 160 71 302 resFam5_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 46` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_46_check :
    resFam5_46 = resFamRow 5 46 ∧ signedGuardCheck 160 71 302 resFam5_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 47` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_47_check :
    resFam5_47 = resFamRow 5 47 ∧ signedGuardCheck 160 71 302 resFam5_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 48` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_48_check :
    resFam5_48 = resFamRow 5 48 ∧ signedGuardCheck 160 71 302 resFam5_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 49` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_49_check :
    resFam5_49 = resFamRow 5 49 ∧ signedGuardCheck 160 71 302 resFam5_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 50` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_50_check :
    resFam5_50 = resFamRow 5 50 ∧ signedGuardCheck 160 71 302 resFam5_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 51` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_51_check :
    resFam5_51 = resFamRow 5 51 ∧ signedGuardCheck 160 71 302 resFam5_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 52` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_52_check :
    resFam5_52 = resFamRow 5 52 ∧ signedGuardCheck 160 71 302 resFam5_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 53` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_53_check :
    resFam5_53 = resFamRow 5 53 ∧ signedGuardCheck 160 71 302 resFam5_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 54` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_54_check :
    resFam5_54 = resFamRow 5 54 ∧ signedGuardCheck 160 71 302 resFam5_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 55` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_55_check :
    resFam5_55 = resFamRow 5 55 ∧ signedGuardCheck 160 71 302 resFam5_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 56` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_56_check :
    resFam5_56 = resFamRow 5 56 ∧ signedGuardCheck 160 71 302 resFam5_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 57` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_57_check :
    resFam5_57 = resFamRow 5 57 ∧ signedGuardCheck 160 71 302 resFam5_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 58` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_58_check :
    resFam5_58 = resFamRow 5 58 ∧ signedGuardCheck 160 71 302 resFam5_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 59` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_59_check :
    resFam5_59 = resFamRow 5 59 ∧ signedGuardCheck 160 71 302 resFam5_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 60` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_60_check :
    resFam5_60 = resFamRow 5 60 ∧ signedGuardCheck 160 71 302 resFam5_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 61` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_61_check :
    resFam5_61 = resFamRow 5 61 ∧ signedGuardCheck 160 71 302 resFam5_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 62` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_62_check :
    resFam5_62 = resFamRow 5 62 ∧ signedGuardCheck 160 71 302 resFam5_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 63` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_63_check :
    resFam5_63 = resFamRow 5 63 ∧ signedGuardCheck 160 71 302 resFam5_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 64` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_64_check :
    resFam5_64 = resFamRow 5 64 ∧ signedGuardCheck 160 71 302 resFam5_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 65` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_65_check :
    resFam5_65 = resFamRow 5 65 ∧ signedGuardCheck 160 71 302 resFam5_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 66` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_66_check :
    resFam5_66 = resFamRow 5 66 ∧ signedGuardCheck 160 71 302 resFam5_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 67` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_67_check :
    resFam5_67 = resFamRow 5 67 ∧ signedGuardCheck 160 71 302 resFam5_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 68` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_68_check :
    resFam5_68 = resFamRow 5 68 ∧ signedGuardCheck 160 71 302 resFam5_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 69` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_69_check :
    resFam5_69 = resFamRow 5 69 ∧ signedGuardCheck 160 71 302 resFam5_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 70` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_70_check :
    resFam5_70 = resFamRow 5 70 ∧ signedGuardCheck 160 71 302 resFam5_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 71` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_71_check :
    resFam5_71 = resFamRow 5 71 ∧ signedGuardCheck 160 71 302 resFam5_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 72` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_72_check :
    resFam5_72 = resFamRow 5 72 ∧ signedGuardCheck 160 71 302 resFam5_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 73` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_73_check :
    resFam5_73 = resFamRow 5 73 ∧ signedGuardCheck 160 71 302 resFam5_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 74` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_74_check :
    resFam5_74 = resFamRow 5 74 ∧ signedGuardCheck 160 71 302 resFam5_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
