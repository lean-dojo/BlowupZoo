/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily3
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 3, indices 0 to 74

Every stored row of family `3` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `3` (the swirl rows) equals `resFamRow 3 0` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_0_check :
    resFam3_0 = resFamRow 3 0 ∧ signedGuardCheck 160 71 302 resFam3_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `3` (the swirl rows) equals `resFamRow 3 1` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_1_check :
    resFam3_1 = resFamRow 3 1 ∧ signedGuardCheck 160 71 302 resFam3_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `3` (the swirl rows) equals `resFamRow 3 2` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_2_check :
    resFam3_2 = resFamRow 3 2 ∧ signedGuardCheck 160 71 302 resFam3_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `3` (the swirl rows) equals `resFamRow 3 3` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_3_check :
    resFam3_3 = resFamRow 3 3 ∧ signedGuardCheck 160 71 302 resFam3_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `3` (the swirl rows) equals `resFamRow 3 4` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_4_check :
    resFam3_4 = resFamRow 3 4 ∧ signedGuardCheck 160 71 302 resFam3_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `3` (the swirl rows) equals `resFamRow 3 5` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_5_check :
    resFam3_5 = resFamRow 3 5 ∧ signedGuardCheck 160 71 302 resFam3_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `3` (the swirl rows) equals `resFamRow 3 6` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_6_check :
    resFam3_6 = resFamRow 3 6 ∧ signedGuardCheck 160 71 302 resFam3_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `3` (the swirl rows) equals `resFamRow 3 7` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_7_check :
    resFam3_7 = resFamRow 3 7 ∧ signedGuardCheck 160 71 302 resFam3_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `3` (the swirl rows) equals `resFamRow 3 8` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_8_check :
    resFam3_8 = resFamRow 3 8 ∧ signedGuardCheck 160 71 302 resFam3_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `3` (the swirl rows) equals `resFamRow 3 9` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_9_check :
    resFam3_9 = resFamRow 3 9 ∧ signedGuardCheck 160 71 302 resFam3_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `3` (the swirl rows) equals `resFamRow 3 10` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_10_check :
    resFam3_10 = resFamRow 3 10 ∧ signedGuardCheck 160 71 302 resFam3_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `3` (the swirl rows) equals `resFamRow 3 11` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_11_check :
    resFam3_11 = resFamRow 3 11 ∧ signedGuardCheck 160 71 302 resFam3_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `3` (the swirl rows) equals `resFamRow 3 12` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_12_check :
    resFam3_12 = resFamRow 3 12 ∧ signedGuardCheck 160 71 302 resFam3_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `3` (the swirl rows) equals `resFamRow 3 13` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_13_check :
    resFam3_13 = resFamRow 3 13 ∧ signedGuardCheck 160 71 302 resFam3_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `3` (the swirl rows) equals `resFamRow 3 14` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_14_check :
    resFam3_14 = resFamRow 3 14 ∧ signedGuardCheck 160 71 302 resFam3_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `3` (the swirl rows) equals `resFamRow 3 15` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_15_check :
    resFam3_15 = resFamRow 3 15 ∧ signedGuardCheck 160 71 302 resFam3_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `3` (the swirl rows) equals `resFamRow 3 16` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_16_check :
    resFam3_16 = resFamRow 3 16 ∧ signedGuardCheck 160 71 302 resFam3_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `3` (the swirl rows) equals `resFamRow 3 17` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_17_check :
    resFam3_17 = resFamRow 3 17 ∧ signedGuardCheck 160 71 302 resFam3_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `3` (the swirl rows) equals `resFamRow 3 18` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_18_check :
    resFam3_18 = resFamRow 3 18 ∧ signedGuardCheck 160 71 302 resFam3_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `3` (the swirl rows) equals `resFamRow 3 19` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_19_check :
    resFam3_19 = resFamRow 3 19 ∧ signedGuardCheck 160 71 302 resFam3_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `3` (the swirl rows) equals `resFamRow 3 20` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_20_check :
    resFam3_20 = resFamRow 3 20 ∧ signedGuardCheck 160 71 302 resFam3_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `3` (the swirl rows) equals `resFamRow 3 21` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_21_check :
    resFam3_21 = resFamRow 3 21 ∧ signedGuardCheck 160 71 302 resFam3_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `3` (the swirl rows) equals `resFamRow 3 22` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_22_check :
    resFam3_22 = resFamRow 3 22 ∧ signedGuardCheck 160 71 302 resFam3_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `3` (the swirl rows) equals `resFamRow 3 23` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_23_check :
    resFam3_23 = resFamRow 3 23 ∧ signedGuardCheck 160 71 302 resFam3_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `3` (the swirl rows) equals `resFamRow 3 24` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_24_check :
    resFam3_24 = resFamRow 3 24 ∧ signedGuardCheck 160 71 302 resFam3_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `3` (the swirl rows) equals `resFamRow 3 25` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_25_check :
    resFam3_25 = resFamRow 3 25 ∧ signedGuardCheck 160 71 302 resFam3_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `3` (the swirl rows) equals `resFamRow 3 26` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_26_check :
    resFam3_26 = resFamRow 3 26 ∧ signedGuardCheck 160 71 302 resFam3_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `3` (the swirl rows) equals `resFamRow 3 27` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_27_check :
    resFam3_27 = resFamRow 3 27 ∧ signedGuardCheck 160 71 302 resFam3_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `3` (the swirl rows) equals `resFamRow 3 28` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_28_check :
    resFam3_28 = resFamRow 3 28 ∧ signedGuardCheck 160 71 302 resFam3_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `3` (the swirl rows) equals `resFamRow 3 29` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_29_check :
    resFam3_29 = resFamRow 3 29 ∧ signedGuardCheck 160 71 302 resFam3_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `3` (the swirl rows) equals `resFamRow 3 30` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_30_check :
    resFam3_30 = resFamRow 3 30 ∧ signedGuardCheck 160 71 302 resFam3_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `3` (the swirl rows) equals `resFamRow 3 31` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_31_check :
    resFam3_31 = resFamRow 3 31 ∧ signedGuardCheck 160 71 302 resFam3_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `3` (the swirl rows) equals `resFamRow 3 32` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_32_check :
    resFam3_32 = resFamRow 3 32 ∧ signedGuardCheck 160 71 302 resFam3_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `3` (the swirl rows) equals `resFamRow 3 33` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_33_check :
    resFam3_33 = resFamRow 3 33 ∧ signedGuardCheck 160 71 302 resFam3_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `3` (the swirl rows) equals `resFamRow 3 34` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_34_check :
    resFam3_34 = resFamRow 3 34 ∧ signedGuardCheck 160 71 302 resFam3_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `3` (the swirl rows) equals `resFamRow 3 35` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_35_check :
    resFam3_35 = resFamRow 3 35 ∧ signedGuardCheck 160 71 302 resFam3_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `3` (the swirl rows) equals `resFamRow 3 36` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_36_check :
    resFam3_36 = resFamRow 3 36 ∧ signedGuardCheck 160 71 302 resFam3_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `3` (the swirl rows) equals `resFamRow 3 37` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_37_check :
    resFam3_37 = resFamRow 3 37 ∧ signedGuardCheck 160 71 302 resFam3_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `3` (the swirl rows) equals `resFamRow 3 38` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_38_check :
    resFam3_38 = resFamRow 3 38 ∧ signedGuardCheck 160 71 302 resFam3_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `3` (the swirl rows) equals `resFamRow 3 39` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_39_check :
    resFam3_39 = resFamRow 3 39 ∧ signedGuardCheck 160 71 302 resFam3_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `3` (the swirl rows) equals `resFamRow 3 40` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_40_check :
    resFam3_40 = resFamRow 3 40 ∧ signedGuardCheck 160 71 302 resFam3_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `3` (the swirl rows) equals `resFamRow 3 41` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_41_check :
    resFam3_41 = resFamRow 3 41 ∧ signedGuardCheck 160 71 302 resFam3_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `3` (the swirl rows) equals `resFamRow 3 42` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_42_check :
    resFam3_42 = resFamRow 3 42 ∧ signedGuardCheck 160 71 302 resFam3_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `3` (the swirl rows) equals `resFamRow 3 43` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_43_check :
    resFam3_43 = resFamRow 3 43 ∧ signedGuardCheck 160 71 302 resFam3_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `3` (the swirl rows) equals `resFamRow 3 44` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_44_check :
    resFam3_44 = resFamRow 3 44 ∧ signedGuardCheck 160 71 302 resFam3_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `3` (the swirl rows) equals `resFamRow 3 45` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_45_check :
    resFam3_45 = resFamRow 3 45 ∧ signedGuardCheck 160 71 302 resFam3_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `3` (the swirl rows) equals `resFamRow 3 46` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_46_check :
    resFam3_46 = resFamRow 3 46 ∧ signedGuardCheck 160 71 302 resFam3_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `3` (the swirl rows) equals `resFamRow 3 47` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_47_check :
    resFam3_47 = resFamRow 3 47 ∧ signedGuardCheck 160 71 302 resFam3_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `3` (the swirl rows) equals `resFamRow 3 48` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_48_check :
    resFam3_48 = resFamRow 3 48 ∧ signedGuardCheck 160 71 302 resFam3_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `3` (the swirl rows) equals `resFamRow 3 49` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_49_check :
    resFam3_49 = resFamRow 3 49 ∧ signedGuardCheck 160 71 302 resFam3_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `3` (the swirl rows) equals `resFamRow 3 50` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_50_check :
    resFam3_50 = resFamRow 3 50 ∧ signedGuardCheck 160 71 302 resFam3_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `3` (the swirl rows) equals `resFamRow 3 51` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_51_check :
    resFam3_51 = resFamRow 3 51 ∧ signedGuardCheck 160 71 302 resFam3_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `3` (the swirl rows) equals `resFamRow 3 52` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_52_check :
    resFam3_52 = resFamRow 3 52 ∧ signedGuardCheck 160 71 302 resFam3_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `3` (the swirl rows) equals `resFamRow 3 53` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_53_check :
    resFam3_53 = resFamRow 3 53 ∧ signedGuardCheck 160 71 302 resFam3_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `3` (the swirl rows) equals `resFamRow 3 54` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_54_check :
    resFam3_54 = resFamRow 3 54 ∧ signedGuardCheck 160 71 302 resFam3_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `3` (the swirl rows) equals `resFamRow 3 55` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_55_check :
    resFam3_55 = resFamRow 3 55 ∧ signedGuardCheck 160 71 302 resFam3_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `3` (the swirl rows) equals `resFamRow 3 56` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_56_check :
    resFam3_56 = resFamRow 3 56 ∧ signedGuardCheck 160 71 302 resFam3_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `3` (the swirl rows) equals `resFamRow 3 57` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_57_check :
    resFam3_57 = resFamRow 3 57 ∧ signedGuardCheck 160 71 302 resFam3_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `3` (the swirl rows) equals `resFamRow 3 58` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_58_check :
    resFam3_58 = resFamRow 3 58 ∧ signedGuardCheck 160 71 302 resFam3_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `3` (the swirl rows) equals `resFamRow 3 59` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_59_check :
    resFam3_59 = resFamRow 3 59 ∧ signedGuardCheck 160 71 302 resFam3_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `3` (the swirl rows) equals `resFamRow 3 60` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_60_check :
    resFam3_60 = resFamRow 3 60 ∧ signedGuardCheck 160 71 302 resFam3_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `3` (the swirl rows) equals `resFamRow 3 61` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_61_check :
    resFam3_61 = resFamRow 3 61 ∧ signedGuardCheck 160 71 302 resFam3_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `3` (the swirl rows) equals `resFamRow 3 62` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_62_check :
    resFam3_62 = resFamRow 3 62 ∧ signedGuardCheck 160 71 302 resFam3_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `3` (the swirl rows) equals `resFamRow 3 63` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_63_check :
    resFam3_63 = resFamRow 3 63 ∧ signedGuardCheck 160 71 302 resFam3_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `3` (the swirl rows) equals `resFamRow 3 64` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_64_check :
    resFam3_64 = resFamRow 3 64 ∧ signedGuardCheck 160 71 302 resFam3_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `3` (the swirl rows) equals `resFamRow 3 65` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_65_check :
    resFam3_65 = resFamRow 3 65 ∧ signedGuardCheck 160 71 302 resFam3_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `3` (the swirl rows) equals `resFamRow 3 66` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_66_check :
    resFam3_66 = resFamRow 3 66 ∧ signedGuardCheck 160 71 302 resFam3_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `3` (the swirl rows) equals `resFamRow 3 67` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_67_check :
    resFam3_67 = resFamRow 3 67 ∧ signedGuardCheck 160 71 302 resFam3_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `3` (the swirl rows) equals `resFamRow 3 68` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_68_check :
    resFam3_68 = resFamRow 3 68 ∧ signedGuardCheck 160 71 302 resFam3_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `3` (the swirl rows) equals `resFamRow 3 69` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_69_check :
    resFam3_69 = resFamRow 3 69 ∧ signedGuardCheck 160 71 302 resFam3_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `3` (the swirl rows) equals `resFamRow 3 70` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_70_check :
    resFam3_70 = resFamRow 3 70 ∧ signedGuardCheck 160 71 302 resFam3_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `3` (the swirl rows) equals `resFamRow 3 71` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_71_check :
    resFam3_71 = resFamRow 3 71 ∧ signedGuardCheck 160 71 302 resFam3_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `3` (the swirl rows) equals `resFamRow 3 72` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_72_check :
    resFam3_72 = resFamRow 3 72 ∧ signedGuardCheck 160 71 302 resFam3_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `3` (the swirl rows) equals `resFamRow 3 73` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_73_check :
    resFam3_73 = resFamRow 3 73 ∧ signedGuardCheck 160 71 302 resFam3_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `3` (the swirl rows) equals `resFamRow 3 74` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_74_check :
    resFam3_74 = resFamRow 3 74 ∧ signedGuardCheck 160 71 302 resFam3_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
