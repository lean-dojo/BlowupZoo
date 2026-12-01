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
# The stored profile rows of source 1

The profile list of source `1`, read from its first row, is the row it copies with every entry at
most `2 ^ 142` in absolute value in the first hundred rows and `2 ^ 130` in the others (one check
per hundred rows, `listCheckFrom`), and the stored sum of the list is its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Profile polar stencil rows `0 ≤ m < 100` of source `1`, read from `resPData1.reverse`, agree
with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `143` (bound
`2^142`) in `232`-bit slots. -/
theorem resPData1_check0 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 143 150) 0
      ((resPData1.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `100 ≤ m < 200` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check1 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 100
      ((resPData1.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `200 ≤ m < 300` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check2 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 200
      ((resPData1.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `300 ≤ m < 400` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check3 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 300
      ((resPData1.reverse.drop 300).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `400 ≤ m < 500` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check4 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 400
      ((resPData1.reverse.drop 400).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `500 ≤ m < 600` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check5 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 500
      ((resPData1.reverse.drop 500).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `600 ≤ m < 700` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check6 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 600
      ((resPData1.reverse.drop 600).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `700 ≤ m < 800` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check7 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 700
      ((resPData1.reverse.drop 700).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `800 ≤ m < 900` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check8 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 800
      ((resPData1.reverse.drop 800).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `900 ≤ m < 1000` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check9 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 900
      ((resPData1.reverse.drop 900).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `1000 ≤ m < 1100` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check10 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 1000
      ((resPData1.reverse.drop 1000).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `1100 ≤ m < 1200` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check11 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 1100
      ((resPData1.reverse.drop 1100).take 100) = true := by
  decide +kernel

/-- Profile polar stencil rows `1200 ≤ m < 1201` of source `1`, read from `resPData1.reverse`,
agree with `fluidDivergenceRow m` and satisfy the `150`-slot signed guard with parameter `131`
(bound `2^130`) in `232`-bit slots. -/
theorem resPData1_check12 :
    listCheckFrom NavierStokes.SpectralProfile.fluidDivergenceRow
      (signedGuardCheck 232 131 150) 1200
      ((resPData1.reverse.drop 1200).take 1) = true := by
  decide +kernel

/-- The stored sum of profile source `1` (polar stencil rows) equals the packed row sum of
`resPData1`. -/
theorem resPDataSum1_check : resPDataSum1 = listRowSum resPData1 := by
  decide +kernel

/-- The stored profile list of source `1` (polar stencil rows) has `1201` rows. -/
theorem resPData1_length : resPData1.length = 1201 := by
  decide +kernel

/-- Row `m` of the profile list of source `1`, read from its first row, by index. -/
theorem resPData1_getD {m : ℕ} (hm : m < 1201) :
    resPData1.reverse.getD m 0 = NavierStokes.SpectralProfile.fluidDivergenceRow m ∧
      signedGuardCheck 232 (if m < 100 then 143 else 131) 150
        (resPData1.reverse.getD m 0) = true := by
  have hl : m < resPData1.reverse.length := by
    rw [List.length_reverse, resPData1_length]; exact hm
  obtain ⟨q, hq⟩ : ∃ q, q = m / 100 := ⟨_, rfl⟩
  have hq' : q < 13 := by omega
  interval_cases q
  · simp only [show m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check0 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check1 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check2 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check3 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check4 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check5 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check6 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check7 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check8 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check9 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check10 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check11 (by omega) (by omega) hl
  · simp only [show ¬ m < 100 by omega, ↓reduceIte]
    exact getD_of_listCheckFrom_take resPData1_check12 (by omega) (by omega) hl

end NavierStokes.Nonuniqueness.Determinant
