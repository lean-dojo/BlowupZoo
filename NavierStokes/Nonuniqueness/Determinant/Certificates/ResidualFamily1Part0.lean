/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily1
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 1, indices 0 to 74

Every stored row of family `1` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_0_check :
    resFam1_0 = resFamRow 1 0 ∧ signedGuardCheck 160 71 301 resFam1_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_1_check :
    resFam1_1 = resFamRow 1 1 ∧ signedGuardCheck 160 71 301 resFam1_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_2_check :
    resFam1_2 = resFamRow 1 2 ∧ signedGuardCheck 160 71 301 resFam1_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_3_check :
    resFam1_3 = resFamRow 1 3 ∧ signedGuardCheck 160 71 301 resFam1_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_4_check :
    resFam1_4 = resFamRow 1 4 ∧ signedGuardCheck 160 71 301 resFam1_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_5_check :
    resFam1_5 = resFamRow 1 5 ∧ signedGuardCheck 160 71 301 resFam1_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_6_check :
    resFam1_6 = resFamRow 1 6 ∧ signedGuardCheck 160 71 301 resFam1_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_7_check :
    resFam1_7 = resFamRow 1 7 ∧ signedGuardCheck 160 71 301 resFam1_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_8_check :
    resFam1_8 = resFamRow 1 8 ∧ signedGuardCheck 160 71 301 resFam1_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_9_check :
    resFam1_9 = resFamRow 1 9 ∧ signedGuardCheck 160 71 301 resFam1_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_10_check :
    resFam1_10 = resFamRow 1 10 ∧ signedGuardCheck 160 71 301 resFam1_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_11_check :
    resFam1_11 = resFamRow 1 11 ∧ signedGuardCheck 160 71 301 resFam1_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_12_check :
    resFam1_12 = resFamRow 1 12 ∧ signedGuardCheck 160 71 301 resFam1_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_13_check :
    resFam1_13 = resFamRow 1 13 ∧ signedGuardCheck 160 71 301 resFam1_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_14_check :
    resFam1_14 = resFamRow 1 14 ∧ signedGuardCheck 160 71 301 resFam1_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_15_check :
    resFam1_15 = resFamRow 1 15 ∧ signedGuardCheck 160 71 301 resFam1_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_16_check :
    resFam1_16 = resFamRow 1 16 ∧ signedGuardCheck 160 71 301 resFam1_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_17_check :
    resFam1_17 = resFamRow 1 17 ∧ signedGuardCheck 160 71 301 resFam1_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_18_check :
    resFam1_18 = resFamRow 1 18 ∧ signedGuardCheck 160 71 301 resFam1_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_19_check :
    resFam1_19 = resFamRow 1 19 ∧ signedGuardCheck 160 71 301 resFam1_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_20_check :
    resFam1_20 = resFamRow 1 20 ∧ signedGuardCheck 160 71 301 resFam1_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_21_check :
    resFam1_21 = resFamRow 1 21 ∧ signedGuardCheck 160 71 301 resFam1_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_22_check :
    resFam1_22 = resFamRow 1 22 ∧ signedGuardCheck 160 71 301 resFam1_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_23_check :
    resFam1_23 = resFamRow 1 23 ∧ signedGuardCheck 160 71 301 resFam1_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_24_check :
    resFam1_24 = resFamRow 1 24 ∧ signedGuardCheck 160 71 301 resFam1_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_25_check :
    resFam1_25 = resFamRow 1 25 ∧ signedGuardCheck 160 71 301 resFam1_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_26_check :
    resFam1_26 = resFamRow 1 26 ∧ signedGuardCheck 160 71 301 resFam1_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_27_check :
    resFam1_27 = resFamRow 1 27 ∧ signedGuardCheck 160 71 301 resFam1_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_28_check :
    resFam1_28 = resFamRow 1 28 ∧ signedGuardCheck 160 71 301 resFam1_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_29_check :
    resFam1_29 = resFamRow 1 29 ∧ signedGuardCheck 160 71 301 resFam1_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_30_check :
    resFam1_30 = resFamRow 1 30 ∧ signedGuardCheck 160 71 301 resFam1_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_31_check :
    resFam1_31 = resFamRow 1 31 ∧ signedGuardCheck 160 71 301 resFam1_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_32_check :
    resFam1_32 = resFamRow 1 32 ∧ signedGuardCheck 160 71 301 resFam1_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_33_check :
    resFam1_33 = resFamRow 1 33 ∧ signedGuardCheck 160 71 301 resFam1_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_34_check :
    resFam1_34 = resFamRow 1 34 ∧ signedGuardCheck 160 71 301 resFam1_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_35_check :
    resFam1_35 = resFamRow 1 35 ∧ signedGuardCheck 160 71 301 resFam1_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_36_check :
    resFam1_36 = resFamRow 1 36 ∧ signedGuardCheck 160 71 301 resFam1_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_37_check :
    resFam1_37 = resFamRow 1 37 ∧ signedGuardCheck 160 71 301 resFam1_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_38_check :
    resFam1_38 = resFamRow 1 38 ∧ signedGuardCheck 160 71 301 resFam1_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_39_check :
    resFam1_39 = resFamRow 1 39 ∧ signedGuardCheck 160 71 301 resFam1_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_40_check :
    resFam1_40 = resFamRow 1 40 ∧ signedGuardCheck 160 71 301 resFam1_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_41_check :
    resFam1_41 = resFamRow 1 41 ∧ signedGuardCheck 160 71 301 resFam1_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_42_check :
    resFam1_42 = resFamRow 1 42 ∧ signedGuardCheck 160 71 301 resFam1_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_43_check :
    resFam1_43 = resFamRow 1 43 ∧ signedGuardCheck 160 71 301 resFam1_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_44_check :
    resFam1_44 = resFamRow 1 44 ∧ signedGuardCheck 160 71 301 resFam1_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_45_check :
    resFam1_45 = resFamRow 1 45 ∧ signedGuardCheck 160 71 301 resFam1_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_46_check :
    resFam1_46 = resFamRow 1 46 ∧ signedGuardCheck 160 71 301 resFam1_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_47_check :
    resFam1_47 = resFamRow 1 47 ∧ signedGuardCheck 160 71 301 resFam1_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_48_check :
    resFam1_48 = resFamRow 1 48 ∧ signedGuardCheck 160 71 301 resFam1_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_49_check :
    resFam1_49 = resFamRow 1 49 ∧ signedGuardCheck 160 71 301 resFam1_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_50_check :
    resFam1_50 = resFamRow 1 50 ∧ signedGuardCheck 160 71 301 resFam1_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_51_check :
    resFam1_51 = resFamRow 1 51 ∧ signedGuardCheck 160 71 301 resFam1_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_52_check :
    resFam1_52 = resFamRow 1 52 ∧ signedGuardCheck 160 71 301 resFam1_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_53_check :
    resFam1_53 = resFamRow 1 53 ∧ signedGuardCheck 160 71 301 resFam1_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_54_check :
    resFam1_54 = resFamRow 1 54 ∧ signedGuardCheck 160 71 301 resFam1_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_55_check :
    resFam1_55 = resFamRow 1 55 ∧ signedGuardCheck 160 71 301 resFam1_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_56_check :
    resFam1_56 = resFamRow 1 56 ∧ signedGuardCheck 160 71 301 resFam1_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_57_check :
    resFam1_57 = resFamRow 1 57 ∧ signedGuardCheck 160 71 301 resFam1_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_58_check :
    resFam1_58 = resFamRow 1 58 ∧ signedGuardCheck 160 71 301 resFam1_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_59_check :
    resFam1_59 = resFamRow 1 59 ∧ signedGuardCheck 160 71 301 resFam1_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_60_check :
    resFam1_60 = resFamRow 1 60 ∧ signedGuardCheck 160 71 301 resFam1_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_61_check :
    resFam1_61 = resFamRow 1 61 ∧ signedGuardCheck 160 71 301 resFam1_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_62_check :
    resFam1_62 = resFamRow 1 62 ∧ signedGuardCheck 160 71 301 resFam1_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_63_check :
    resFam1_63 = resFamRow 1 63 ∧ signedGuardCheck 160 71 301 resFam1_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_64_check :
    resFam1_64 = resFamRow 1 64 ∧ signedGuardCheck 160 71 301 resFam1_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_65_check :
    resFam1_65 = resFamRow 1 65 ∧ signedGuardCheck 160 71 301 resFam1_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_66_check :
    resFam1_66 = resFamRow 1 66 ∧ signedGuardCheck 160 71 301 resFam1_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_67_check :
    resFam1_67 = resFamRow 1 67 ∧ signedGuardCheck 160 71 301 resFam1_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_68_check :
    resFam1_68 = resFamRow 1 68 ∧ signedGuardCheck 160 71 301 resFam1_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_69_check :
    resFam1_69 = resFamRow 1 69 ∧ signedGuardCheck 160 71 301 resFam1_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_70_check :
    resFam1_70 = resFamRow 1 70 ∧ signedGuardCheck 160 71 301 resFam1_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_71_check :
    resFam1_71 = resFamRow 1 71 ∧ signedGuardCheck 160 71 301 resFam1_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_72_check :
    resFam1_72 = resFamRow 1 72 ∧ signedGuardCheck 160 71 301 resFam1_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_73_check :
    resFam1_73 = resFamRow 1 73 ∧ signedGuardCheck 160 71 301 resFam1_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_74_check :
    resFam1_74 = resFamRow 1 74 ∧ signedGuardCheck 160 71 301 resFam1_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
