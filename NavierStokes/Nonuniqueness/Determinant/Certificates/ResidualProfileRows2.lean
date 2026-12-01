/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualProfileLists
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationData
public import CAS.Numerics.PackedRowSums
import Mathlib.Tactic.IntervalCases

/-!
# The stored profile rows of source 2

The profile list of source `2`, read from its first row, is the row it copies with every entry at
most `2 ^ 140` in absolute value (one check per hundred rows, `listCheckFrom`), and the stored sum
of the list is its sum. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Profile swirl rows `0 ≤ m < 100` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check0 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 0
      ((resPData2.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `100 ≤ m < 200` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check1 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 100
      ((resPData2.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `200 ≤ m < 300` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check2 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 200
      ((resPData2.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `300 ≤ m < 400` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check3 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 300
      ((resPData2.reverse.drop 300).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `400 ≤ m < 500` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check4 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 400
      ((resPData2.reverse.drop 400).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `500 ≤ m < 600` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check5 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 500
      ((resPData2.reverse.drop 500).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `600 ≤ m < 700` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check6 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 600
      ((resPData2.reverse.drop 600).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `700 ≤ m < 800` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check7 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 700
      ((resPData2.reverse.drop 700).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `800 ≤ m < 900` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check8 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 800
      ((resPData2.reverse.drop 800).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `900 ≤ m < 1000` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check9 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 900
      ((resPData2.reverse.drop 900).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `1000 ≤ m < 1100` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check10 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 1000
      ((resPData2.reverse.drop 1000).take 100) = true := by
  decide +kernel

/-- Profile swirl rows `1100 ≤ m < 1200` of source `2`, read from `resPData2.reverse`, agree with
`fluidSwirlRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData2_check11 :
    listCheckFrom NavierStokes.SpectralProfile.fluidSwirlRowAt
      (signedGuardCheck 232 141 150) 1100
      ((resPData2.reverse.drop 1100).take 100) = true := by
  decide +kernel

/-- The stored sum of profile source `2` (swirl rows) equals the packed row sum of `resPData2`. -/
theorem resPDataSum2_check : resPDataSum2 = listRowSum resPData2 := by
  decide +kernel

/-- The stored profile list of source `2` (swirl rows) has `1200` rows. -/
theorem resPData2_length : resPData2.length = 1200 := by
  decide +kernel

/-- Row `m` of the profile list of source `2`, read from its first row, by index. -/
theorem resPData2_getD {m : ℕ} (hm : m < 1200) :
    resPData2.reverse.getD m 0 = NavierStokes.SpectralProfile.fluidSwirlRowAt m ∧
      signedGuardCheck 232 141 150
        (resPData2.reverse.getD m 0) = true := by
  have hl : m < resPData2.reverse.length := by
    rw [List.length_reverse, resPData2_length]; exact hm
  obtain ⟨q, hq⟩ : ∃ q, q = m / 100 := ⟨_, rfl⟩
  have hq' : q < 12 := by omega
  interval_cases q
  · exact getD_of_listCheckFrom_take resPData2_check0 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check1 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check2 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check3 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check4 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check5 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check6 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check7 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check8 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check9 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check10 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData2_check11 (by omega) (by omega) hl

end NavierStokes.Nonuniqueness.Determinant
