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
# The stored profile rows of source 0

The profile list of source `0`, read from its first row, is the row it copies with every entry at
most `2 ^ 140` in absolute value (one check per hundred rows, `listCheckFrom`), and the stored sum
of the list is its sum. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Profile radial rows `0 ≤ m < 100` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check0 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 0
      ((resPData0.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Profile radial rows `100 ≤ m < 200` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check1 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 100
      ((resPData0.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Profile radial rows `200 ≤ m < 300` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check2 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 200
      ((resPData0.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- Profile radial rows `300 ≤ m < 400` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check3 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 300
      ((resPData0.reverse.drop 300).take 100) = true := by
  decide +kernel

/-- Profile radial rows `400 ≤ m < 500` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check4 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 400
      ((resPData0.reverse.drop 400).take 100) = true := by
  decide +kernel

/-- Profile radial rows `500 ≤ m < 600` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check5 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 500
      ((resPData0.reverse.drop 500).take 100) = true := by
  decide +kernel

/-- Profile radial rows `600 ≤ m < 700` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check6 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 600
      ((resPData0.reverse.drop 600).take 100) = true := by
  decide +kernel

/-- Profile radial rows `700 ≤ m < 800` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check7 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 700
      ((resPData0.reverse.drop 700).take 100) = true := by
  decide +kernel

/-- Profile radial rows `800 ≤ m < 900` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check8 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 800
      ((resPData0.reverse.drop 800).take 100) = true := by
  decide +kernel

/-- Profile radial rows `900 ≤ m < 1000` of source `0`, read from `resPData0.reverse`, agree with
`fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound `2^140`)
in `232`-bit slots. -/
theorem resPData0_check9 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 900
      ((resPData0.reverse.drop 900).take 100) = true := by
  decide +kernel

/-- Profile radial rows `1000 ≤ m < 1100` of source `0`, read from `resPData0.reverse`, agree
with `fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound
`2^140`) in `232`-bit slots. -/
theorem resPData0_check10 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 1000
      ((resPData0.reverse.drop 1000).take 100) = true := by
  decide +kernel

/-- Profile radial rows `1100 ≤ m < 1200` of source `0`, read from `resPData0.reverse`, agree
with `fluidRadialRowAt m` and satisfy the `150`-slot signed guard with parameter `141` (bound
`2^140`) in `232`-bit slots. -/
theorem resPData0_check11 :
    listCheckFrom NavierStokes.SpectralProfile.fluidRadialRowAt
      (signedGuardCheck 232 141 150) 1100
      ((resPData0.reverse.drop 1100).take 100) = true := by
  decide +kernel

/-- The stored sum of profile source `0` (radial rows) equals the packed row sum of `resPData0`. -/
theorem resPDataSum0_check : resPDataSum0 = listRowSum resPData0 := by
  decide +kernel

/-- The stored profile list of source `0` (radial rows) has `1200` rows. -/
theorem resPData0_length : resPData0.length = 1200 := by
  decide +kernel

/-- Row `m` of the profile list of source `0`, read from its first row, by index. -/
theorem resPData0_getD {m : ℕ} (hm : m < 1200) :
    resPData0.reverse.getD m 0 = NavierStokes.SpectralProfile.fluidRadialRowAt m ∧
      signedGuardCheck 232 141 150
        (resPData0.reverse.getD m 0) = true := by
  have hl : m < resPData0.reverse.length := by
    rw [List.length_reverse, resPData0_length]; exact hm
  obtain ⟨q, hq⟩ : ∃ q, q = m / 100 := ⟨_, rfl⟩
  have hq' : q < 12 := by omega
  interval_cases q
  · exact getD_of_listCheckFrom_take resPData0_check0 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check1 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check2 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check3 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check4 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check5 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check6 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check7 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check8 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check9 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check10 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take resPData0_check11 (by omega) (by omega) hl

end NavierStokes.Nonuniqueness.Determinant
