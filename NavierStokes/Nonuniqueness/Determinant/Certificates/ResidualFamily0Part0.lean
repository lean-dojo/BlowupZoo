/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily0
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 0, indices 0 to 74

Every stored row of family `0` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `0` (the scalar rows) equals `resFamRow 0 0` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_0_check :
    resFam0_0 = resFamRow 0 0 ∧ signedGuardCheck 160 71 301 resFam0_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `0` (the scalar rows) equals `resFamRow 0 1` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_1_check :
    resFam0_1 = resFamRow 0 1 ∧ signedGuardCheck 160 71 301 resFam0_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `0` (the scalar rows) equals `resFamRow 0 2` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_2_check :
    resFam0_2 = resFamRow 0 2 ∧ signedGuardCheck 160 71 301 resFam0_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `0` (the scalar rows) equals `resFamRow 0 3` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_3_check :
    resFam0_3 = resFamRow 0 3 ∧ signedGuardCheck 160 71 301 resFam0_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `0` (the scalar rows) equals `resFamRow 0 4` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_4_check :
    resFam0_4 = resFamRow 0 4 ∧ signedGuardCheck 160 71 301 resFam0_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `0` (the scalar rows) equals `resFamRow 0 5` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_5_check :
    resFam0_5 = resFamRow 0 5 ∧ signedGuardCheck 160 71 301 resFam0_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `0` (the scalar rows) equals `resFamRow 0 6` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_6_check :
    resFam0_6 = resFamRow 0 6 ∧ signedGuardCheck 160 71 301 resFam0_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `0` (the scalar rows) equals `resFamRow 0 7` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_7_check :
    resFam0_7 = resFamRow 0 7 ∧ signedGuardCheck 160 71 301 resFam0_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `0` (the scalar rows) equals `resFamRow 0 8` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_8_check :
    resFam0_8 = resFamRow 0 8 ∧ signedGuardCheck 160 71 301 resFam0_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `0` (the scalar rows) equals `resFamRow 0 9` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_9_check :
    resFam0_9 = resFamRow 0 9 ∧ signedGuardCheck 160 71 301 resFam0_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `0` (the scalar rows) equals `resFamRow 0 10` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_10_check :
    resFam0_10 = resFamRow 0 10 ∧ signedGuardCheck 160 71 301 resFam0_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `0` (the scalar rows) equals `resFamRow 0 11` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_11_check :
    resFam0_11 = resFamRow 0 11 ∧ signedGuardCheck 160 71 301 resFam0_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `0` (the scalar rows) equals `resFamRow 0 12` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_12_check :
    resFam0_12 = resFamRow 0 12 ∧ signedGuardCheck 160 71 301 resFam0_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `0` (the scalar rows) equals `resFamRow 0 13` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_13_check :
    resFam0_13 = resFamRow 0 13 ∧ signedGuardCheck 160 71 301 resFam0_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `0` (the scalar rows) equals `resFamRow 0 14` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_14_check :
    resFam0_14 = resFamRow 0 14 ∧ signedGuardCheck 160 71 301 resFam0_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `0` (the scalar rows) equals `resFamRow 0 15` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_15_check :
    resFam0_15 = resFamRow 0 15 ∧ signedGuardCheck 160 71 301 resFam0_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `0` (the scalar rows) equals `resFamRow 0 16` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_16_check :
    resFam0_16 = resFamRow 0 16 ∧ signedGuardCheck 160 71 301 resFam0_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `0` (the scalar rows) equals `resFamRow 0 17` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_17_check :
    resFam0_17 = resFamRow 0 17 ∧ signedGuardCheck 160 71 301 resFam0_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `0` (the scalar rows) equals `resFamRow 0 18` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_18_check :
    resFam0_18 = resFamRow 0 18 ∧ signedGuardCheck 160 71 301 resFam0_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `0` (the scalar rows) equals `resFamRow 0 19` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_19_check :
    resFam0_19 = resFamRow 0 19 ∧ signedGuardCheck 160 71 301 resFam0_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `0` (the scalar rows) equals `resFamRow 0 20` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_20_check :
    resFam0_20 = resFamRow 0 20 ∧ signedGuardCheck 160 71 301 resFam0_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `0` (the scalar rows) equals `resFamRow 0 21` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_21_check :
    resFam0_21 = resFamRow 0 21 ∧ signedGuardCheck 160 71 301 resFam0_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `0` (the scalar rows) equals `resFamRow 0 22` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_22_check :
    resFam0_22 = resFamRow 0 22 ∧ signedGuardCheck 160 71 301 resFam0_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `0` (the scalar rows) equals `resFamRow 0 23` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_23_check :
    resFam0_23 = resFamRow 0 23 ∧ signedGuardCheck 160 71 301 resFam0_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `0` (the scalar rows) equals `resFamRow 0 24` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_24_check :
    resFam0_24 = resFamRow 0 24 ∧ signedGuardCheck 160 71 301 resFam0_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `0` (the scalar rows) equals `resFamRow 0 25` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_25_check :
    resFam0_25 = resFamRow 0 25 ∧ signedGuardCheck 160 71 301 resFam0_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `0` (the scalar rows) equals `resFamRow 0 26` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_26_check :
    resFam0_26 = resFamRow 0 26 ∧ signedGuardCheck 160 71 301 resFam0_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `0` (the scalar rows) equals `resFamRow 0 27` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_27_check :
    resFam0_27 = resFamRow 0 27 ∧ signedGuardCheck 160 71 301 resFam0_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `0` (the scalar rows) equals `resFamRow 0 28` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_28_check :
    resFam0_28 = resFamRow 0 28 ∧ signedGuardCheck 160 71 301 resFam0_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `0` (the scalar rows) equals `resFamRow 0 29` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_29_check :
    resFam0_29 = resFamRow 0 29 ∧ signedGuardCheck 160 71 301 resFam0_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `0` (the scalar rows) equals `resFamRow 0 30` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_30_check :
    resFam0_30 = resFamRow 0 30 ∧ signedGuardCheck 160 71 301 resFam0_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `0` (the scalar rows) equals `resFamRow 0 31` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_31_check :
    resFam0_31 = resFamRow 0 31 ∧ signedGuardCheck 160 71 301 resFam0_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `0` (the scalar rows) equals `resFamRow 0 32` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_32_check :
    resFam0_32 = resFamRow 0 32 ∧ signedGuardCheck 160 71 301 resFam0_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `0` (the scalar rows) equals `resFamRow 0 33` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_33_check :
    resFam0_33 = resFamRow 0 33 ∧ signedGuardCheck 160 71 301 resFam0_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `0` (the scalar rows) equals `resFamRow 0 34` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_34_check :
    resFam0_34 = resFamRow 0 34 ∧ signedGuardCheck 160 71 301 resFam0_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `0` (the scalar rows) equals `resFamRow 0 35` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_35_check :
    resFam0_35 = resFamRow 0 35 ∧ signedGuardCheck 160 71 301 resFam0_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `0` (the scalar rows) equals `resFamRow 0 36` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_36_check :
    resFam0_36 = resFamRow 0 36 ∧ signedGuardCheck 160 71 301 resFam0_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `0` (the scalar rows) equals `resFamRow 0 37` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_37_check :
    resFam0_37 = resFamRow 0 37 ∧ signedGuardCheck 160 71 301 resFam0_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `0` (the scalar rows) equals `resFamRow 0 38` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_38_check :
    resFam0_38 = resFamRow 0 38 ∧ signedGuardCheck 160 71 301 resFam0_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `0` (the scalar rows) equals `resFamRow 0 39` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_39_check :
    resFam0_39 = resFamRow 0 39 ∧ signedGuardCheck 160 71 301 resFam0_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `0` (the scalar rows) equals `resFamRow 0 40` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_40_check :
    resFam0_40 = resFamRow 0 40 ∧ signedGuardCheck 160 71 301 resFam0_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `0` (the scalar rows) equals `resFamRow 0 41` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_41_check :
    resFam0_41 = resFamRow 0 41 ∧ signedGuardCheck 160 71 301 resFam0_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `0` (the scalar rows) equals `resFamRow 0 42` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_42_check :
    resFam0_42 = resFamRow 0 42 ∧ signedGuardCheck 160 71 301 resFam0_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `0` (the scalar rows) equals `resFamRow 0 43` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_43_check :
    resFam0_43 = resFamRow 0 43 ∧ signedGuardCheck 160 71 301 resFam0_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `0` (the scalar rows) equals `resFamRow 0 44` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_44_check :
    resFam0_44 = resFamRow 0 44 ∧ signedGuardCheck 160 71 301 resFam0_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `0` (the scalar rows) equals `resFamRow 0 45` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_45_check :
    resFam0_45 = resFamRow 0 45 ∧ signedGuardCheck 160 71 301 resFam0_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `0` (the scalar rows) equals `resFamRow 0 46` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_46_check :
    resFam0_46 = resFamRow 0 46 ∧ signedGuardCheck 160 71 301 resFam0_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `0` (the scalar rows) equals `resFamRow 0 47` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_47_check :
    resFam0_47 = resFamRow 0 47 ∧ signedGuardCheck 160 71 301 resFam0_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `0` (the scalar rows) equals `resFamRow 0 48` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_48_check :
    resFam0_48 = resFamRow 0 48 ∧ signedGuardCheck 160 71 301 resFam0_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `0` (the scalar rows) equals `resFamRow 0 49` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_49_check :
    resFam0_49 = resFamRow 0 49 ∧ signedGuardCheck 160 71 301 resFam0_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `0` (the scalar rows) equals `resFamRow 0 50` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_50_check :
    resFam0_50 = resFamRow 0 50 ∧ signedGuardCheck 160 71 301 resFam0_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `0` (the scalar rows) equals `resFamRow 0 51` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_51_check :
    resFam0_51 = resFamRow 0 51 ∧ signedGuardCheck 160 71 301 resFam0_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `0` (the scalar rows) equals `resFamRow 0 52` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_52_check :
    resFam0_52 = resFamRow 0 52 ∧ signedGuardCheck 160 71 301 resFam0_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `0` (the scalar rows) equals `resFamRow 0 53` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_53_check :
    resFam0_53 = resFamRow 0 53 ∧ signedGuardCheck 160 71 301 resFam0_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `0` (the scalar rows) equals `resFamRow 0 54` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_54_check :
    resFam0_54 = resFamRow 0 54 ∧ signedGuardCheck 160 71 301 resFam0_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `0` (the scalar rows) equals `resFamRow 0 55` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_55_check :
    resFam0_55 = resFamRow 0 55 ∧ signedGuardCheck 160 71 301 resFam0_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `0` (the scalar rows) equals `resFamRow 0 56` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_56_check :
    resFam0_56 = resFamRow 0 56 ∧ signedGuardCheck 160 71 301 resFam0_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `0` (the scalar rows) equals `resFamRow 0 57` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_57_check :
    resFam0_57 = resFamRow 0 57 ∧ signedGuardCheck 160 71 301 resFam0_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `0` (the scalar rows) equals `resFamRow 0 58` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_58_check :
    resFam0_58 = resFamRow 0 58 ∧ signedGuardCheck 160 71 301 resFam0_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `0` (the scalar rows) equals `resFamRow 0 59` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_59_check :
    resFam0_59 = resFamRow 0 59 ∧ signedGuardCheck 160 71 301 resFam0_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `0` (the scalar rows) equals `resFamRow 0 60` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_60_check :
    resFam0_60 = resFamRow 0 60 ∧ signedGuardCheck 160 71 301 resFam0_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `0` (the scalar rows) equals `resFamRow 0 61` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_61_check :
    resFam0_61 = resFamRow 0 61 ∧ signedGuardCheck 160 71 301 resFam0_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `0` (the scalar rows) equals `resFamRow 0 62` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_62_check :
    resFam0_62 = resFamRow 0 62 ∧ signedGuardCheck 160 71 301 resFam0_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `0` (the scalar rows) equals `resFamRow 0 63` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_63_check :
    resFam0_63 = resFamRow 0 63 ∧ signedGuardCheck 160 71 301 resFam0_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `0` (the scalar rows) equals `resFamRow 0 64` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_64_check :
    resFam0_64 = resFamRow 0 64 ∧ signedGuardCheck 160 71 301 resFam0_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `0` (the scalar rows) equals `resFamRow 0 65` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_65_check :
    resFam0_65 = resFamRow 0 65 ∧ signedGuardCheck 160 71 301 resFam0_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `0` (the scalar rows) equals `resFamRow 0 66` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_66_check :
    resFam0_66 = resFamRow 0 66 ∧ signedGuardCheck 160 71 301 resFam0_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `0` (the scalar rows) equals `resFamRow 0 67` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_67_check :
    resFam0_67 = resFamRow 0 67 ∧ signedGuardCheck 160 71 301 resFam0_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `0` (the scalar rows) equals `resFamRow 0 68` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_68_check :
    resFam0_68 = resFamRow 0 68 ∧ signedGuardCheck 160 71 301 resFam0_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `0` (the scalar rows) equals `resFamRow 0 69` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_69_check :
    resFam0_69 = resFamRow 0 69 ∧ signedGuardCheck 160 71 301 resFam0_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `0` (the scalar rows) equals `resFamRow 0 70` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_70_check :
    resFam0_70 = resFamRow 0 70 ∧ signedGuardCheck 160 71 301 resFam0_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `0` (the scalar rows) equals `resFamRow 0 71` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_71_check :
    resFam0_71 = resFamRow 0 71 ∧ signedGuardCheck 160 71 301 resFam0_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `0` (the scalar rows) equals `resFamRow 0 72` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_72_check :
    resFam0_72 = resFamRow 0 72 ∧ signedGuardCheck 160 71 301 resFam0_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `0` (the scalar rows) equals `resFamRow 0 73` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_73_check :
    resFam0_73 = resFamRow 0 73 ∧ signedGuardCheck 160 71 301 resFam0_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `0` (the scalar rows) equals `resFamRow 0 74` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_74_check :
    resFam0_74 = resFamRow 0 74 ∧ signedGuardCheck 160 71 301 resFam0_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
