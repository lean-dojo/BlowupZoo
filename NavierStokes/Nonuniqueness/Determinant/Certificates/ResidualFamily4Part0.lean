/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily4
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 4, indices 0 to 74

Every stored row of family `4` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `0` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 0` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_0_check :
    resFam4_0 = resFamRow 4 0 ∧ signedGuardCheck 160 71 302 resFam4_0 = true := by
  decide +kernel

/-- Stored angular row `1` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 1` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_1_check :
    resFam4_1 = resFamRow 4 1 ∧ signedGuardCheck 160 71 302 resFam4_1 = true := by
  decide +kernel

/-- Stored angular row `2` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 2` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_2_check :
    resFam4_2 = resFamRow 4 2 ∧ signedGuardCheck 160 71 302 resFam4_2 = true := by
  decide +kernel

/-- Stored angular row `3` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 3` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_3_check :
    resFam4_3 = resFamRow 4 3 ∧ signedGuardCheck 160 71 302 resFam4_3 = true := by
  decide +kernel

/-- Stored angular row `4` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 4` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_4_check :
    resFam4_4 = resFamRow 4 4 ∧ signedGuardCheck 160 71 302 resFam4_4 = true := by
  decide +kernel

/-- Stored angular row `5` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 5` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_5_check :
    resFam4_5 = resFamRow 4 5 ∧ signedGuardCheck 160 71 302 resFam4_5 = true := by
  decide +kernel

/-- Stored angular row `6` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 6` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_6_check :
    resFam4_6 = resFamRow 4 6 ∧ signedGuardCheck 160 71 302 resFam4_6 = true := by
  decide +kernel

/-- Stored angular row `7` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 7` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_7_check :
    resFam4_7 = resFamRow 4 7 ∧ signedGuardCheck 160 71 302 resFam4_7 = true := by
  decide +kernel

/-- Stored angular row `8` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 8` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_8_check :
    resFam4_8 = resFamRow 4 8 ∧ signedGuardCheck 160 71 302 resFam4_8 = true := by
  decide +kernel

/-- Stored angular row `9` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 9` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_9_check :
    resFam4_9 = resFamRow 4 9 ∧ signedGuardCheck 160 71 302 resFam4_9 = true := by
  decide +kernel

/-- Stored angular row `10` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 10` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_10_check :
    resFam4_10 = resFamRow 4 10 ∧ signedGuardCheck 160 71 302 resFam4_10 = true := by
  decide +kernel

/-- Stored angular row `11` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 11` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_11_check :
    resFam4_11 = resFamRow 4 11 ∧ signedGuardCheck 160 71 302 resFam4_11 = true := by
  decide +kernel

/-- Stored angular row `12` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 12` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_12_check :
    resFam4_12 = resFamRow 4 12 ∧ signedGuardCheck 160 71 302 resFam4_12 = true := by
  decide +kernel

/-- Stored angular row `13` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 13` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_13_check :
    resFam4_13 = resFamRow 4 13 ∧ signedGuardCheck 160 71 302 resFam4_13 = true := by
  decide +kernel

/-- Stored angular row `14` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 14` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_14_check :
    resFam4_14 = resFamRow 4 14 ∧ signedGuardCheck 160 71 302 resFam4_14 = true := by
  decide +kernel

/-- Stored angular row `15` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 15` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_15_check :
    resFam4_15 = resFamRow 4 15 ∧ signedGuardCheck 160 71 302 resFam4_15 = true := by
  decide +kernel

/-- Stored angular row `16` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 16` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_16_check :
    resFam4_16 = resFamRow 4 16 ∧ signedGuardCheck 160 71 302 resFam4_16 = true := by
  decide +kernel

/-- Stored angular row `17` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 17` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_17_check :
    resFam4_17 = resFamRow 4 17 ∧ signedGuardCheck 160 71 302 resFam4_17 = true := by
  decide +kernel

/-- Stored angular row `18` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 18` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_18_check :
    resFam4_18 = resFamRow 4 18 ∧ signedGuardCheck 160 71 302 resFam4_18 = true := by
  decide +kernel

/-- Stored angular row `19` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 19` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_19_check :
    resFam4_19 = resFamRow 4 19 ∧ signedGuardCheck 160 71 302 resFam4_19 = true := by
  decide +kernel

/-- Stored angular row `20` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 20` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_20_check :
    resFam4_20 = resFamRow 4 20 ∧ signedGuardCheck 160 71 302 resFam4_20 = true := by
  decide +kernel

/-- Stored angular row `21` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 21` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_21_check :
    resFam4_21 = resFamRow 4 21 ∧ signedGuardCheck 160 71 302 resFam4_21 = true := by
  decide +kernel

/-- Stored angular row `22` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 22` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_22_check :
    resFam4_22 = resFamRow 4 22 ∧ signedGuardCheck 160 71 302 resFam4_22 = true := by
  decide +kernel

/-- Stored angular row `23` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 23` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_23_check :
    resFam4_23 = resFamRow 4 23 ∧ signedGuardCheck 160 71 302 resFam4_23 = true := by
  decide +kernel

/-- Stored angular row `24` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 24` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_24_check :
    resFam4_24 = resFamRow 4 24 ∧ signedGuardCheck 160 71 302 resFam4_24 = true := by
  decide +kernel

/-- Stored angular row `25` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 25` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_25_check :
    resFam4_25 = resFamRow 4 25 ∧ signedGuardCheck 160 71 302 resFam4_25 = true := by
  decide +kernel

/-- Stored angular row `26` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 26` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_26_check :
    resFam4_26 = resFamRow 4 26 ∧ signedGuardCheck 160 71 302 resFam4_26 = true := by
  decide +kernel

/-- Stored angular row `27` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 27` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_27_check :
    resFam4_27 = resFamRow 4 27 ∧ signedGuardCheck 160 71 302 resFam4_27 = true := by
  decide +kernel

/-- Stored angular row `28` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 28` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_28_check :
    resFam4_28 = resFamRow 4 28 ∧ signedGuardCheck 160 71 302 resFam4_28 = true := by
  decide +kernel

/-- Stored angular row `29` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 29` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_29_check :
    resFam4_29 = resFamRow 4 29 ∧ signedGuardCheck 160 71 302 resFam4_29 = true := by
  decide +kernel

/-- Stored angular row `30` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 30` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_30_check :
    resFam4_30 = resFamRow 4 30 ∧ signedGuardCheck 160 71 302 resFam4_30 = true := by
  decide +kernel

/-- Stored angular row `31` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 31` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_31_check :
    resFam4_31 = resFamRow 4 31 ∧ signedGuardCheck 160 71 302 resFam4_31 = true := by
  decide +kernel

/-- Stored angular row `32` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 32` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_32_check :
    resFam4_32 = resFamRow 4 32 ∧ signedGuardCheck 160 71 302 resFam4_32 = true := by
  decide +kernel

/-- Stored angular row `33` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 33` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_33_check :
    resFam4_33 = resFamRow 4 33 ∧ signedGuardCheck 160 71 302 resFam4_33 = true := by
  decide +kernel

/-- Stored angular row `34` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 34` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_34_check :
    resFam4_34 = resFamRow 4 34 ∧ signedGuardCheck 160 71 302 resFam4_34 = true := by
  decide +kernel

/-- Stored angular row `35` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 35` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_35_check :
    resFam4_35 = resFamRow 4 35 ∧ signedGuardCheck 160 71 302 resFam4_35 = true := by
  decide +kernel

/-- Stored angular row `36` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 36` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_36_check :
    resFam4_36 = resFamRow 4 36 ∧ signedGuardCheck 160 71 302 resFam4_36 = true := by
  decide +kernel

/-- Stored angular row `37` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 37` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_37_check :
    resFam4_37 = resFamRow 4 37 ∧ signedGuardCheck 160 71 302 resFam4_37 = true := by
  decide +kernel

/-- Stored angular row `38` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 38` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_38_check :
    resFam4_38 = resFamRow 4 38 ∧ signedGuardCheck 160 71 302 resFam4_38 = true := by
  decide +kernel

/-- Stored angular row `39` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 39` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_39_check :
    resFam4_39 = resFamRow 4 39 ∧ signedGuardCheck 160 71 302 resFam4_39 = true := by
  decide +kernel

/-- Stored angular row `40` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 40` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_40_check :
    resFam4_40 = resFamRow 4 40 ∧ signedGuardCheck 160 71 302 resFam4_40 = true := by
  decide +kernel

/-- Stored angular row `41` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 41` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_41_check :
    resFam4_41 = resFamRow 4 41 ∧ signedGuardCheck 160 71 302 resFam4_41 = true := by
  decide +kernel

/-- Stored angular row `42` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 42` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_42_check :
    resFam4_42 = resFamRow 4 42 ∧ signedGuardCheck 160 71 302 resFam4_42 = true := by
  decide +kernel

/-- Stored angular row `43` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 43` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_43_check :
    resFam4_43 = resFamRow 4 43 ∧ signedGuardCheck 160 71 302 resFam4_43 = true := by
  decide +kernel

/-- Stored angular row `44` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 44` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_44_check :
    resFam4_44 = resFamRow 4 44 ∧ signedGuardCheck 160 71 302 resFam4_44 = true := by
  decide +kernel

/-- Stored angular row `45` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 45` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_45_check :
    resFam4_45 = resFamRow 4 45 ∧ signedGuardCheck 160 71 302 resFam4_45 = true := by
  decide +kernel

/-- Stored angular row `46` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 46` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_46_check :
    resFam4_46 = resFamRow 4 46 ∧ signedGuardCheck 160 71 302 resFam4_46 = true := by
  decide +kernel

/-- Stored angular row `47` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 47` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_47_check :
    resFam4_47 = resFamRow 4 47 ∧ signedGuardCheck 160 71 302 resFam4_47 = true := by
  decide +kernel

/-- Stored angular row `48` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 48` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_48_check :
    resFam4_48 = resFamRow 4 48 ∧ signedGuardCheck 160 71 302 resFam4_48 = true := by
  decide +kernel

/-- Stored angular row `49` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 49` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_49_check :
    resFam4_49 = resFamRow 4 49 ∧ signedGuardCheck 160 71 302 resFam4_49 = true := by
  decide +kernel

/-- Stored angular row `50` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 50` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_50_check :
    resFam4_50 = resFamRow 4 50 ∧ signedGuardCheck 160 71 302 resFam4_50 = true := by
  decide +kernel

/-- Stored angular row `51` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 51` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_51_check :
    resFam4_51 = resFamRow 4 51 ∧ signedGuardCheck 160 71 302 resFam4_51 = true := by
  decide +kernel

/-- Stored angular row `52` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 52` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_52_check :
    resFam4_52 = resFamRow 4 52 ∧ signedGuardCheck 160 71 302 resFam4_52 = true := by
  decide +kernel

/-- Stored angular row `53` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 53` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_53_check :
    resFam4_53 = resFamRow 4 53 ∧ signedGuardCheck 160 71 302 resFam4_53 = true := by
  decide +kernel

/-- Stored angular row `54` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 54` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_54_check :
    resFam4_54 = resFamRow 4 54 ∧ signedGuardCheck 160 71 302 resFam4_54 = true := by
  decide +kernel

/-- Stored angular row `55` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 55` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_55_check :
    resFam4_55 = resFamRow 4 55 ∧ signedGuardCheck 160 71 302 resFam4_55 = true := by
  decide +kernel

/-- Stored angular row `56` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 56` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_56_check :
    resFam4_56 = resFamRow 4 56 ∧ signedGuardCheck 160 71 302 resFam4_56 = true := by
  decide +kernel

/-- Stored angular row `57` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 57` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_57_check :
    resFam4_57 = resFamRow 4 57 ∧ signedGuardCheck 160 71 302 resFam4_57 = true := by
  decide +kernel

/-- Stored angular row `58` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 58` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_58_check :
    resFam4_58 = resFamRow 4 58 ∧ signedGuardCheck 160 71 302 resFam4_58 = true := by
  decide +kernel

/-- Stored angular row `59` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 59` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_59_check :
    resFam4_59 = resFamRow 4 59 ∧ signedGuardCheck 160 71 302 resFam4_59 = true := by
  decide +kernel

/-- Stored angular row `60` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 60` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_60_check :
    resFam4_60 = resFamRow 4 60 ∧ signedGuardCheck 160 71 302 resFam4_60 = true := by
  decide +kernel

/-- Stored angular row `61` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 61` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_61_check :
    resFam4_61 = resFamRow 4 61 ∧ signedGuardCheck 160 71 302 resFam4_61 = true := by
  decide +kernel

/-- Stored angular row `62` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 62` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_62_check :
    resFam4_62 = resFamRow 4 62 ∧ signedGuardCheck 160 71 302 resFam4_62 = true := by
  decide +kernel

/-- Stored angular row `63` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 63` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_63_check :
    resFam4_63 = resFamRow 4 63 ∧ signedGuardCheck 160 71 302 resFam4_63 = true := by
  decide +kernel

/-- Stored angular row `64` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 64` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_64_check :
    resFam4_64 = resFamRow 4 64 ∧ signedGuardCheck 160 71 302 resFam4_64 = true := by
  decide +kernel

/-- Stored angular row `65` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 65` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_65_check :
    resFam4_65 = resFamRow 4 65 ∧ signedGuardCheck 160 71 302 resFam4_65 = true := by
  decide +kernel

/-- Stored angular row `66` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 66` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_66_check :
    resFam4_66 = resFamRow 4 66 ∧ signedGuardCheck 160 71 302 resFam4_66 = true := by
  decide +kernel

/-- Stored angular row `67` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 67` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_67_check :
    resFam4_67 = resFamRow 4 67 ∧ signedGuardCheck 160 71 302 resFam4_67 = true := by
  decide +kernel

/-- Stored angular row `68` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 68` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_68_check :
    resFam4_68 = resFamRow 4 68 ∧ signedGuardCheck 160 71 302 resFam4_68 = true := by
  decide +kernel

/-- Stored angular row `69` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 69` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_69_check :
    resFam4_69 = resFamRow 4 69 ∧ signedGuardCheck 160 71 302 resFam4_69 = true := by
  decide +kernel

/-- Stored angular row `70` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 70` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_70_check :
    resFam4_70 = resFamRow 4 70 ∧ signedGuardCheck 160 71 302 resFam4_70 = true := by
  decide +kernel

/-- Stored angular row `71` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 71` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_71_check :
    resFam4_71 = resFamRow 4 71 ∧ signedGuardCheck 160 71 302 resFam4_71 = true := by
  decide +kernel

/-- Stored angular row `72` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 72` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_72_check :
    resFam4_72 = resFamRow 4 72 ∧ signedGuardCheck 160 71 302 resFam4_72 = true := by
  decide +kernel

/-- Stored angular row `73` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 73` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_73_check :
    resFam4_73 = resFamRow 4 73 ∧ signedGuardCheck 160 71 302 resFam4_73 = true := by
  decide +kernel

/-- Stored angular row `74` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 74` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_74_check :
    resFam4_74 = resFamRow 4 74 ∧ signedGuardCheck 160 71 302 resFam4_74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
