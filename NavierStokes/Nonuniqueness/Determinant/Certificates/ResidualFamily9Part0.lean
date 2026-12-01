/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily9
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 9, indices 0 to 74

Every stored row of family `9` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_0_check :
    resFam9_0 = resFamRow 9 0 ∧ signedGuardCheck 160 71 301 resFam9_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_1_check :
    resFam9_1 = resFamRow 9 1 ∧ signedGuardCheck 160 71 301 resFam9_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_2_check :
    resFam9_2 = resFamRow 9 2 ∧ signedGuardCheck 160 71 301 resFam9_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_3_check :
    resFam9_3 = resFamRow 9 3 ∧ signedGuardCheck 160 71 301 resFam9_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_4_check :
    resFam9_4 = resFamRow 9 4 ∧ signedGuardCheck 160 71 301 resFam9_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_5_check :
    resFam9_5 = resFamRow 9 5 ∧ signedGuardCheck 160 71 301 resFam9_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_6_check :
    resFam9_6 = resFamRow 9 6 ∧ signedGuardCheck 160 71 301 resFam9_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_7_check :
    resFam9_7 = resFamRow 9 7 ∧ signedGuardCheck 160 71 301 resFam9_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_8_check :
    resFam9_8 = resFamRow 9 8 ∧ signedGuardCheck 160 71 301 resFam9_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_9_check :
    resFam9_9 = resFamRow 9 9 ∧ signedGuardCheck 160 71 301 resFam9_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_10_check :
    resFam9_10 = resFamRow 9 10 ∧ signedGuardCheck 160 71 301 resFam9_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_11_check :
    resFam9_11 = resFamRow 9 11 ∧ signedGuardCheck 160 71 301 resFam9_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_12_check :
    resFam9_12 = resFamRow 9 12 ∧ signedGuardCheck 160 71 301 resFam9_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_13_check :
    resFam9_13 = resFamRow 9 13 ∧ signedGuardCheck 160 71 301 resFam9_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_14_check :
    resFam9_14 = resFamRow 9 14 ∧ signedGuardCheck 160 71 301 resFam9_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_15_check :
    resFam9_15 = resFamRow 9 15 ∧ signedGuardCheck 160 71 301 resFam9_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_16_check :
    resFam9_16 = resFamRow 9 16 ∧ signedGuardCheck 160 71 301 resFam9_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_17_check :
    resFam9_17 = resFamRow 9 17 ∧ signedGuardCheck 160 71 301 resFam9_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_18_check :
    resFam9_18 = resFamRow 9 18 ∧ signedGuardCheck 160 71 301 resFam9_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_19_check :
    resFam9_19 = resFamRow 9 19 ∧ signedGuardCheck 160 71 301 resFam9_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_20_check :
    resFam9_20 = resFamRow 9 20 ∧ signedGuardCheck 160 71 301 resFam9_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_21_check :
    resFam9_21 = resFamRow 9 21 ∧ signedGuardCheck 160 71 301 resFam9_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_22_check :
    resFam9_22 = resFamRow 9 22 ∧ signedGuardCheck 160 71 301 resFam9_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_23_check :
    resFam9_23 = resFamRow 9 23 ∧ signedGuardCheck 160 71 301 resFam9_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_24_check :
    resFam9_24 = resFamRow 9 24 ∧ signedGuardCheck 160 71 301 resFam9_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_25_check :
    resFam9_25 = resFamRow 9 25 ∧ signedGuardCheck 160 71 301 resFam9_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_26_check :
    resFam9_26 = resFamRow 9 26 ∧ signedGuardCheck 160 71 301 resFam9_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_27_check :
    resFam9_27 = resFamRow 9 27 ∧ signedGuardCheck 160 71 301 resFam9_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_28_check :
    resFam9_28 = resFamRow 9 28 ∧ signedGuardCheck 160 71 301 resFam9_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_29_check :
    resFam9_29 = resFamRow 9 29 ∧ signedGuardCheck 160 71 301 resFam9_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_30_check :
    resFam9_30 = resFamRow 9 30 ∧ signedGuardCheck 160 71 301 resFam9_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_31_check :
    resFam9_31 = resFamRow 9 31 ∧ signedGuardCheck 160 71 301 resFam9_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_32_check :
    resFam9_32 = resFamRow 9 32 ∧ signedGuardCheck 160 71 301 resFam9_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_33_check :
    resFam9_33 = resFamRow 9 33 ∧ signedGuardCheck 160 71 301 resFam9_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_34_check :
    resFam9_34 = resFamRow 9 34 ∧ signedGuardCheck 160 71 301 resFam9_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_35_check :
    resFam9_35 = resFamRow 9 35 ∧ signedGuardCheck 160 71 301 resFam9_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_36_check :
    resFam9_36 = resFamRow 9 36 ∧ signedGuardCheck 160 71 301 resFam9_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_37_check :
    resFam9_37 = resFamRow 9 37 ∧ signedGuardCheck 160 71 301 resFam9_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_38_check :
    resFam9_38 = resFamRow 9 38 ∧ signedGuardCheck 160 71 301 resFam9_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_39_check :
    resFam9_39 = resFamRow 9 39 ∧ signedGuardCheck 160 71 301 resFam9_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_40_check :
    resFam9_40 = resFamRow 9 40 ∧ signedGuardCheck 160 71 301 resFam9_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_41_check :
    resFam9_41 = resFamRow 9 41 ∧ signedGuardCheck 160 71 301 resFam9_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_42_check :
    resFam9_42 = resFamRow 9 42 ∧ signedGuardCheck 160 71 301 resFam9_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_43_check :
    resFam9_43 = resFamRow 9 43 ∧ signedGuardCheck 160 71 301 resFam9_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_44_check :
    resFam9_44 = resFamRow 9 44 ∧ signedGuardCheck 160 71 301 resFam9_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_45_check :
    resFam9_45 = resFamRow 9 45 ∧ signedGuardCheck 160 71 301 resFam9_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_46_check :
    resFam9_46 = resFamRow 9 46 ∧ signedGuardCheck 160 71 301 resFam9_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_47_check :
    resFam9_47 = resFamRow 9 47 ∧ signedGuardCheck 160 71 301 resFam9_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_48_check :
    resFam9_48 = resFamRow 9 48 ∧ signedGuardCheck 160 71 301 resFam9_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_49_check :
    resFam9_49 = resFamRow 9 49 ∧ signedGuardCheck 160 71 301 resFam9_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_50_check :
    resFam9_50 = resFamRow 9 50 ∧ signedGuardCheck 160 71 301 resFam9_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_51_check :
    resFam9_51 = resFamRow 9 51 ∧ signedGuardCheck 160 71 301 resFam9_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_52_check :
    resFam9_52 = resFamRow 9 52 ∧ signedGuardCheck 160 71 301 resFam9_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_53_check :
    resFam9_53 = resFamRow 9 53 ∧ signedGuardCheck 160 71 301 resFam9_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_54_check :
    resFam9_54 = resFamRow 9 54 ∧ signedGuardCheck 160 71 301 resFam9_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_55_check :
    resFam9_55 = resFamRow 9 55 ∧ signedGuardCheck 160 71 301 resFam9_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_56_check :
    resFam9_56 = resFamRow 9 56 ∧ signedGuardCheck 160 71 301 resFam9_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_57_check :
    resFam9_57 = resFamRow 9 57 ∧ signedGuardCheck 160 71 301 resFam9_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_58_check :
    resFam9_58 = resFamRow 9 58 ∧ signedGuardCheck 160 71 301 resFam9_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_59_check :
    resFam9_59 = resFamRow 9 59 ∧ signedGuardCheck 160 71 301 resFam9_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_60_check :
    resFam9_60 = resFamRow 9 60 ∧ signedGuardCheck 160 71 301 resFam9_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_61_check :
    resFam9_61 = resFamRow 9 61 ∧ signedGuardCheck 160 71 301 resFam9_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_62_check :
    resFam9_62 = resFamRow 9 62 ∧ signedGuardCheck 160 71 301 resFam9_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_63_check :
    resFam9_63 = resFamRow 9 63 ∧ signedGuardCheck 160 71 301 resFam9_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_64_check :
    resFam9_64 = resFamRow 9 64 ∧ signedGuardCheck 160 71 301 resFam9_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_65_check :
    resFam9_65 = resFamRow 9 65 ∧ signedGuardCheck 160 71 301 resFam9_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_66_check :
    resFam9_66 = resFamRow 9 66 ∧ signedGuardCheck 160 71 301 resFam9_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_67_check :
    resFam9_67 = resFamRow 9 67 ∧ signedGuardCheck 160 71 301 resFam9_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_68_check :
    resFam9_68 = resFamRow 9 68 ∧ signedGuardCheck 160 71 301 resFam9_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_69_check :
    resFam9_69 = resFamRow 9 69 ∧ signedGuardCheck 160 71 301 resFam9_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_70_check :
    resFam9_70 = resFamRow 9 70 ∧ signedGuardCheck 160 71 301 resFam9_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_71_check :
    resFam9_71 = resFamRow 9 71 ∧ signedGuardCheck 160 71 301 resFam9_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_72_check :
    resFam9_72 = resFamRow 9 72 ∧ signedGuardCheck 160 71 301 resFam9_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_73_check :
    resFam9_73 = resFamRow 9 73 ∧ signedGuardCheck 160 71 301 resFam9_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_74_check :
    resFam9_74 = resFamRow 9 74 ∧ signedGuardCheck 160 71 301 resFam9_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
