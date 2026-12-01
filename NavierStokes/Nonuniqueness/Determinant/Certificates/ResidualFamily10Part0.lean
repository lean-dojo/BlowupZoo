/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily10
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 10, indices 0 to 74

Every stored row of family `10` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 0` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_0_check :
    resFam10_0 = resFamRow 10 0 ∧ signedGuardCheck 160 71 301 resFam10_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 1` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_1_check :
    resFam10_1 = resFamRow 10 1 ∧ signedGuardCheck 160 71 301 resFam10_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 2` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_2_check :
    resFam10_2 = resFamRow 10 2 ∧ signedGuardCheck 160 71 301 resFam10_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 3` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_3_check :
    resFam10_3 = resFamRow 10 3 ∧ signedGuardCheck 160 71 301 resFam10_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 4` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_4_check :
    resFam10_4 = resFamRow 10 4 ∧ signedGuardCheck 160 71 301 resFam10_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 5` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_5_check :
    resFam10_5 = resFamRow 10 5 ∧ signedGuardCheck 160 71 301 resFam10_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 6` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_6_check :
    resFam10_6 = resFamRow 10 6 ∧ signedGuardCheck 160 71 301 resFam10_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 7` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_7_check :
    resFam10_7 = resFamRow 10 7 ∧ signedGuardCheck 160 71 301 resFam10_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 8` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_8_check :
    resFam10_8 = resFamRow 10 8 ∧ signedGuardCheck 160 71 301 resFam10_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 9` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_9_check :
    resFam10_9 = resFamRow 10 9 ∧ signedGuardCheck 160 71 301 resFam10_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 10` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_10_check :
    resFam10_10 = resFamRow 10 10 ∧ signedGuardCheck 160 71 301 resFam10_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 11` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_11_check :
    resFam10_11 = resFamRow 10 11 ∧ signedGuardCheck 160 71 301 resFam10_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 12` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_12_check :
    resFam10_12 = resFamRow 10 12 ∧ signedGuardCheck 160 71 301 resFam10_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 13` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_13_check :
    resFam10_13 = resFamRow 10 13 ∧ signedGuardCheck 160 71 301 resFam10_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 14` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_14_check :
    resFam10_14 = resFamRow 10 14 ∧ signedGuardCheck 160 71 301 resFam10_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 15` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_15_check :
    resFam10_15 = resFamRow 10 15 ∧ signedGuardCheck 160 71 301 resFam10_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 16` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_16_check :
    resFam10_16 = resFamRow 10 16 ∧ signedGuardCheck 160 71 301 resFam10_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 17` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_17_check :
    resFam10_17 = resFamRow 10 17 ∧ signedGuardCheck 160 71 301 resFam10_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 18` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_18_check :
    resFam10_18 = resFamRow 10 18 ∧ signedGuardCheck 160 71 301 resFam10_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 19` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_19_check :
    resFam10_19 = resFamRow 10 19 ∧ signedGuardCheck 160 71 301 resFam10_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 20` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_20_check :
    resFam10_20 = resFamRow 10 20 ∧ signedGuardCheck 160 71 301 resFam10_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 21` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_21_check :
    resFam10_21 = resFamRow 10 21 ∧ signedGuardCheck 160 71 301 resFam10_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 22` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_22_check :
    resFam10_22 = resFamRow 10 22 ∧ signedGuardCheck 160 71 301 resFam10_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 23` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_23_check :
    resFam10_23 = resFamRow 10 23 ∧ signedGuardCheck 160 71 301 resFam10_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 24` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_24_check :
    resFam10_24 = resFamRow 10 24 ∧ signedGuardCheck 160 71 301 resFam10_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 25` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_25_check :
    resFam10_25 = resFamRow 10 25 ∧ signedGuardCheck 160 71 301 resFam10_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 26` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_26_check :
    resFam10_26 = resFamRow 10 26 ∧ signedGuardCheck 160 71 301 resFam10_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 27` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_27_check :
    resFam10_27 = resFamRow 10 27 ∧ signedGuardCheck 160 71 301 resFam10_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 28` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_28_check :
    resFam10_28 = resFamRow 10 28 ∧ signedGuardCheck 160 71 301 resFam10_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 29` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_29_check :
    resFam10_29 = resFamRow 10 29 ∧ signedGuardCheck 160 71 301 resFam10_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 30` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_30_check :
    resFam10_30 = resFamRow 10 30 ∧ signedGuardCheck 160 71 301 resFam10_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 31` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_31_check :
    resFam10_31 = resFamRow 10 31 ∧ signedGuardCheck 160 71 301 resFam10_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 32` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_32_check :
    resFam10_32 = resFamRow 10 32 ∧ signedGuardCheck 160 71 301 resFam10_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 33` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_33_check :
    resFam10_33 = resFamRow 10 33 ∧ signedGuardCheck 160 71 301 resFam10_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 34` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_34_check :
    resFam10_34 = resFamRow 10 34 ∧ signedGuardCheck 160 71 301 resFam10_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 35` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_35_check :
    resFam10_35 = resFamRow 10 35 ∧ signedGuardCheck 160 71 301 resFam10_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 36` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_36_check :
    resFam10_36 = resFamRow 10 36 ∧ signedGuardCheck 160 71 301 resFam10_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 37` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_37_check :
    resFam10_37 = resFamRow 10 37 ∧ signedGuardCheck 160 71 301 resFam10_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 38` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_38_check :
    resFam10_38 = resFamRow 10 38 ∧ signedGuardCheck 160 71 301 resFam10_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 39` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_39_check :
    resFam10_39 = resFamRow 10 39 ∧ signedGuardCheck 160 71 301 resFam10_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 40` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_40_check :
    resFam10_40 = resFamRow 10 40 ∧ signedGuardCheck 160 71 301 resFam10_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 41` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_41_check :
    resFam10_41 = resFamRow 10 41 ∧ signedGuardCheck 160 71 301 resFam10_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 42` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_42_check :
    resFam10_42 = resFamRow 10 42 ∧ signedGuardCheck 160 71 301 resFam10_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 43` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_43_check :
    resFam10_43 = resFamRow 10 43 ∧ signedGuardCheck 160 71 301 resFam10_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 44` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_44_check :
    resFam10_44 = resFamRow 10 44 ∧ signedGuardCheck 160 71 301 resFam10_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 45` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_45_check :
    resFam10_45 = resFamRow 10 45 ∧ signedGuardCheck 160 71 301 resFam10_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 46` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_46_check :
    resFam10_46 = resFamRow 10 46 ∧ signedGuardCheck 160 71 301 resFam10_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 47` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_47_check :
    resFam10_47 = resFamRow 10 47 ∧ signedGuardCheck 160 71 301 resFam10_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 48` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_48_check :
    resFam10_48 = resFamRow 10 48 ∧ signedGuardCheck 160 71 301 resFam10_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 49` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_49_check :
    resFam10_49 = resFamRow 10 49 ∧ signedGuardCheck 160 71 301 resFam10_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 50` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_50_check :
    resFam10_50 = resFamRow 10 50 ∧ signedGuardCheck 160 71 301 resFam10_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 51` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_51_check :
    resFam10_51 = resFamRow 10 51 ∧ signedGuardCheck 160 71 301 resFam10_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 52` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_52_check :
    resFam10_52 = resFamRow 10 52 ∧ signedGuardCheck 160 71 301 resFam10_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 53` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_53_check :
    resFam10_53 = resFamRow 10 53 ∧ signedGuardCheck 160 71 301 resFam10_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 54` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_54_check :
    resFam10_54 = resFamRow 10 54 ∧ signedGuardCheck 160 71 301 resFam10_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 55` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_55_check :
    resFam10_55 = resFamRow 10 55 ∧ signedGuardCheck 160 71 301 resFam10_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 56` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_56_check :
    resFam10_56 = resFamRow 10 56 ∧ signedGuardCheck 160 71 301 resFam10_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 57` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_57_check :
    resFam10_57 = resFamRow 10 57 ∧ signedGuardCheck 160 71 301 resFam10_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 58` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_58_check :
    resFam10_58 = resFamRow 10 58 ∧ signedGuardCheck 160 71 301 resFam10_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 59` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_59_check :
    resFam10_59 = resFamRow 10 59 ∧ signedGuardCheck 160 71 301 resFam10_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 60` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_60_check :
    resFam10_60 = resFamRow 10 60 ∧ signedGuardCheck 160 71 301 resFam10_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 61` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_61_check :
    resFam10_61 = resFamRow 10 61 ∧ signedGuardCheck 160 71 301 resFam10_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 62` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_62_check :
    resFam10_62 = resFamRow 10 62 ∧ signedGuardCheck 160 71 301 resFam10_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 63` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_63_check :
    resFam10_63 = resFamRow 10 63 ∧ signedGuardCheck 160 71 301 resFam10_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 64` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_64_check :
    resFam10_64 = resFamRow 10 64 ∧ signedGuardCheck 160 71 301 resFam10_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 65` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_65_check :
    resFam10_65 = resFamRow 10 65 ∧ signedGuardCheck 160 71 301 resFam10_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 66` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_66_check :
    resFam10_66 = resFamRow 10 66 ∧ signedGuardCheck 160 71 301 resFam10_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 67` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_67_check :
    resFam10_67 = resFamRow 10 67 ∧ signedGuardCheck 160 71 301 resFam10_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 68` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_68_check :
    resFam10_68 = resFamRow 10 68 ∧ signedGuardCheck 160 71 301 resFam10_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 69` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_69_check :
    resFam10_69 = resFamRow 10 69 ∧ signedGuardCheck 160 71 301 resFam10_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 70` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_70_check :
    resFam10_70 = resFamRow 10 70 ∧ signedGuardCheck 160 71 301 resFam10_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 71` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_71_check :
    resFam10_71 = resFamRow 10 71 ∧ signedGuardCheck 160 71 301 resFam10_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 72` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_72_check :
    resFam10_72 = resFamRow 10 72 ∧ signedGuardCheck 160 71 301 resFam10_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 73` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_73_check :
    resFam10_73 = resFamRow 10 73 ∧ signedGuardCheck 160 71 301 resFam10_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 74` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_74_check :
    resFam10_74 = resFamRow 10 74 ∧ signedGuardCheck 160 71 301 resFam10_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
