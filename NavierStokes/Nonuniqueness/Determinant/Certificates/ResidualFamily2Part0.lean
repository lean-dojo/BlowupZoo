/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily2
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 2, indices 0 to 74

Every stored row of family `2` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_0_check :
    resFam2_0 = resFamRow 2 0 ∧ signedGuardCheck 160 71 301 resFam2_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_1_check :
    resFam2_1 = resFamRow 2 1 ∧ signedGuardCheck 160 71 301 resFam2_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_2_check :
    resFam2_2 = resFamRow 2 2 ∧ signedGuardCheck 160 71 301 resFam2_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_3_check :
    resFam2_3 = resFamRow 2 3 ∧ signedGuardCheck 160 71 301 resFam2_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_4_check :
    resFam2_4 = resFamRow 2 4 ∧ signedGuardCheck 160 71 301 resFam2_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_5_check :
    resFam2_5 = resFamRow 2 5 ∧ signedGuardCheck 160 71 301 resFam2_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_6_check :
    resFam2_6 = resFamRow 2 6 ∧ signedGuardCheck 160 71 301 resFam2_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_7_check :
    resFam2_7 = resFamRow 2 7 ∧ signedGuardCheck 160 71 301 resFam2_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_8_check :
    resFam2_8 = resFamRow 2 8 ∧ signedGuardCheck 160 71 301 resFam2_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_9_check :
    resFam2_9 = resFamRow 2 9 ∧ signedGuardCheck 160 71 301 resFam2_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_10_check :
    resFam2_10 = resFamRow 2 10 ∧ signedGuardCheck 160 71 301 resFam2_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_11_check :
    resFam2_11 = resFamRow 2 11 ∧ signedGuardCheck 160 71 301 resFam2_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_12_check :
    resFam2_12 = resFamRow 2 12 ∧ signedGuardCheck 160 71 301 resFam2_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_13_check :
    resFam2_13 = resFamRow 2 13 ∧ signedGuardCheck 160 71 301 resFam2_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_14_check :
    resFam2_14 = resFamRow 2 14 ∧ signedGuardCheck 160 71 301 resFam2_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_15_check :
    resFam2_15 = resFamRow 2 15 ∧ signedGuardCheck 160 71 301 resFam2_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_16_check :
    resFam2_16 = resFamRow 2 16 ∧ signedGuardCheck 160 71 301 resFam2_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_17_check :
    resFam2_17 = resFamRow 2 17 ∧ signedGuardCheck 160 71 301 resFam2_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_18_check :
    resFam2_18 = resFamRow 2 18 ∧ signedGuardCheck 160 71 301 resFam2_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_19_check :
    resFam2_19 = resFamRow 2 19 ∧ signedGuardCheck 160 71 301 resFam2_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_20_check :
    resFam2_20 = resFamRow 2 20 ∧ signedGuardCheck 160 71 301 resFam2_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_21_check :
    resFam2_21 = resFamRow 2 21 ∧ signedGuardCheck 160 71 301 resFam2_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_22_check :
    resFam2_22 = resFamRow 2 22 ∧ signedGuardCheck 160 71 301 resFam2_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_23_check :
    resFam2_23 = resFamRow 2 23 ∧ signedGuardCheck 160 71 301 resFam2_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_24_check :
    resFam2_24 = resFamRow 2 24 ∧ signedGuardCheck 160 71 301 resFam2_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_25_check :
    resFam2_25 = resFamRow 2 25 ∧ signedGuardCheck 160 71 301 resFam2_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_26_check :
    resFam2_26 = resFamRow 2 26 ∧ signedGuardCheck 160 71 301 resFam2_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_27_check :
    resFam2_27 = resFamRow 2 27 ∧ signedGuardCheck 160 71 301 resFam2_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_28_check :
    resFam2_28 = resFamRow 2 28 ∧ signedGuardCheck 160 71 301 resFam2_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_29_check :
    resFam2_29 = resFamRow 2 29 ∧ signedGuardCheck 160 71 301 resFam2_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_30_check :
    resFam2_30 = resFamRow 2 30 ∧ signedGuardCheck 160 71 301 resFam2_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_31_check :
    resFam2_31 = resFamRow 2 31 ∧ signedGuardCheck 160 71 301 resFam2_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_32_check :
    resFam2_32 = resFamRow 2 32 ∧ signedGuardCheck 160 71 301 resFam2_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_33_check :
    resFam2_33 = resFamRow 2 33 ∧ signedGuardCheck 160 71 301 resFam2_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_34_check :
    resFam2_34 = resFamRow 2 34 ∧ signedGuardCheck 160 71 301 resFam2_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_35_check :
    resFam2_35 = resFamRow 2 35 ∧ signedGuardCheck 160 71 301 resFam2_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_36_check :
    resFam2_36 = resFamRow 2 36 ∧ signedGuardCheck 160 71 301 resFam2_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_37_check :
    resFam2_37 = resFamRow 2 37 ∧ signedGuardCheck 160 71 301 resFam2_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_38_check :
    resFam2_38 = resFamRow 2 38 ∧ signedGuardCheck 160 71 301 resFam2_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_39_check :
    resFam2_39 = resFamRow 2 39 ∧ signedGuardCheck 160 71 301 resFam2_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_40_check :
    resFam2_40 = resFamRow 2 40 ∧ signedGuardCheck 160 71 301 resFam2_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_41_check :
    resFam2_41 = resFamRow 2 41 ∧ signedGuardCheck 160 71 301 resFam2_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_42_check :
    resFam2_42 = resFamRow 2 42 ∧ signedGuardCheck 160 71 301 resFam2_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_43_check :
    resFam2_43 = resFamRow 2 43 ∧ signedGuardCheck 160 71 301 resFam2_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_44_check :
    resFam2_44 = resFamRow 2 44 ∧ signedGuardCheck 160 71 301 resFam2_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_45_check :
    resFam2_45 = resFamRow 2 45 ∧ signedGuardCheck 160 71 301 resFam2_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_46_check :
    resFam2_46 = resFamRow 2 46 ∧ signedGuardCheck 160 71 301 resFam2_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_47_check :
    resFam2_47 = resFamRow 2 47 ∧ signedGuardCheck 160 71 301 resFam2_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_48_check :
    resFam2_48 = resFamRow 2 48 ∧ signedGuardCheck 160 71 301 resFam2_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_49_check :
    resFam2_49 = resFamRow 2 49 ∧ signedGuardCheck 160 71 301 resFam2_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_50_check :
    resFam2_50 = resFamRow 2 50 ∧ signedGuardCheck 160 71 301 resFam2_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_51_check :
    resFam2_51 = resFamRow 2 51 ∧ signedGuardCheck 160 71 301 resFam2_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_52_check :
    resFam2_52 = resFamRow 2 52 ∧ signedGuardCheck 160 71 301 resFam2_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_53_check :
    resFam2_53 = resFamRow 2 53 ∧ signedGuardCheck 160 71 301 resFam2_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_54_check :
    resFam2_54 = resFamRow 2 54 ∧ signedGuardCheck 160 71 301 resFam2_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_55_check :
    resFam2_55 = resFamRow 2 55 ∧ signedGuardCheck 160 71 301 resFam2_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_56_check :
    resFam2_56 = resFamRow 2 56 ∧ signedGuardCheck 160 71 301 resFam2_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_57_check :
    resFam2_57 = resFamRow 2 57 ∧ signedGuardCheck 160 71 301 resFam2_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_58_check :
    resFam2_58 = resFamRow 2 58 ∧ signedGuardCheck 160 71 301 resFam2_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_59_check :
    resFam2_59 = resFamRow 2 59 ∧ signedGuardCheck 160 71 301 resFam2_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_60_check :
    resFam2_60 = resFamRow 2 60 ∧ signedGuardCheck 160 71 301 resFam2_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_61_check :
    resFam2_61 = resFamRow 2 61 ∧ signedGuardCheck 160 71 301 resFam2_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_62_check :
    resFam2_62 = resFamRow 2 62 ∧ signedGuardCheck 160 71 301 resFam2_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_63_check :
    resFam2_63 = resFamRow 2 63 ∧ signedGuardCheck 160 71 301 resFam2_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_64_check :
    resFam2_64 = resFamRow 2 64 ∧ signedGuardCheck 160 71 301 resFam2_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_65_check :
    resFam2_65 = resFamRow 2 65 ∧ signedGuardCheck 160 71 301 resFam2_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_66_check :
    resFam2_66 = resFamRow 2 66 ∧ signedGuardCheck 160 71 301 resFam2_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_67_check :
    resFam2_67 = resFamRow 2 67 ∧ signedGuardCheck 160 71 301 resFam2_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_68_check :
    resFam2_68 = resFamRow 2 68 ∧ signedGuardCheck 160 71 301 resFam2_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_69_check :
    resFam2_69 = resFamRow 2 69 ∧ signedGuardCheck 160 71 301 resFam2_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_70_check :
    resFam2_70 = resFamRow 2 70 ∧ signedGuardCheck 160 71 301 resFam2_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_71_check :
    resFam2_71 = resFamRow 2 71 ∧ signedGuardCheck 160 71 301 resFam2_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_72_check :
    resFam2_72 = resFamRow 2 72 ∧ signedGuardCheck 160 71 301 resFam2_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_73_check :
    resFam2_73 = resFamRow 2 73 ∧ signedGuardCheck 160 71 301 resFam2_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_74_check :
    resFam2_74 = resFamRow 2 74 ∧ signedGuardCheck 160 71 301 resFam2_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
