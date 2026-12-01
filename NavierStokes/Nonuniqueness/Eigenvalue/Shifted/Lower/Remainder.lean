/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder0Part7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder1Part7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder2Part7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderEnergy
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Family -- shake: keep

/-!
# The remainder of the tables of the lower family

The remainder of the tables `Q` of the lower family, shift `21/200`: every row of every component
passes the kernel check (`remainder_check`, from `Remainder*Part*`), so every remainder coefficient
`Q - P / 4 + (21/200) W` is at most `2^-36` (`abs_remainderCoeff_le`); the top radial row of every
stored field is the zero row (`radial_top_check`), so the remainder field of every field has energy
at most `π³ 22³ / 4 · 3 · 301 · 150 · 2^-72` (`integral_norm_remainderField_sq_le`). Written by
`Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open MeasureTheory Real CAS.Numerics

/-- The top radial row of every stored field is the zero row. -/
theorem radial_top_check (a : Fin 25) : (tablesN a).radial.getNat 299 = biasRow 40 150 := by
  revert a
  cega [fast, batch := 25]

/-- The top radial row of every stored field vanishes. -/
theorem radial_top_eq_zero {a : ℕ} (ha : a < 25) (m : Fin 300) (l : Fin 150)
    (hm : (m : ℕ) + 1 = 300) : (family.fieldN a).radial m l = 0 :=
  fieldN_radial_top_eq_zero ha (radial_top_check ⟨a, ha⟩) m l hm

/-- Every row of every component passes the remainder check. -/
theorem remainder_check {k : ℕ} (hk : k < 3) {i : ℕ} (hi : i < 301) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt 21 200 75 11 k i =
      true := by
  interval_cases k
  · -- component 0
    rcases lt_or_ge i 38 with h | h
    · have := remainder0_check0 ⟨i - 0, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 76 with h | h
    · have := remainder0_check1 ⟨i - 38, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 114 with h | h
    · have := remainder0_check2 ⟨i - 76, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 152 with h | h
    · have := remainder0_check3 ⟨i - 114, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 190 with h | h
    · have := remainder0_check4 ⟨i - 152, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 228 with h | h
    · have := remainder0_check5 ⟨i - 190, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 266 with h | h
    · have := remainder0_check6 ⟨i - 228, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have := remainder0_check7 ⟨i - 266, by omega⟩
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · -- component 1
    rcases lt_or_ge i 38 with h | h
    · have := remainder1_check0 ⟨i - 0, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 76 with h | h
    · have := remainder1_check1 ⟨i - 38, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 114 with h | h
    · have := remainder1_check2 ⟨i - 76, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 152 with h | h
    · have := remainder1_check3 ⟨i - 114, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 190 with h | h
    · have := remainder1_check4 ⟨i - 152, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 228 with h | h
    · have := remainder1_check5 ⟨i - 190, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 266 with h | h
    · have := remainder1_check6 ⟨i - 228, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have := remainder1_check7 ⟨i - 266, by omega⟩
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · -- component 2
    rcases lt_or_ge i 38 with h | h
    · have := remainder2_check0 ⟨i - 0, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 76 with h | h
    · have := remainder2_check1 ⟨i - 38, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 114 with h | h
    · have := remainder2_check2 ⟨i - 76, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 152 with h | h
    · have := remainder2_check3 ⟨i - 114, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 190 with h | h
    · have := remainder2_check4 ⟨i - 152, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 228 with h | h
    · have := remainder2_check5 ⟨i - 190, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    rcases lt_or_ge i 266 with h | h
    · have := remainder2_check6 ⟨i - 228, by omega⟩
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have := remainder2_check7 ⟨i - 266, by omega⟩
    rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **The remainder coefficients of the lower family** are at most `2^-36`. -/
theorem abs_remainderCoeff_le {a : ℕ} (ha : a < 25) (k : Fin 3) (i : Fin 301) (j : Fin 150) :
    |remainderCoeff family qRowAt (21 / 200) a k i j| ≤ 1 / 2 ^ 36 := by
  have h := Shifted.abs_remainderCoeff_le isDataTable (n := 21) (d := 200) (gMix := 75)
    (gSw := 11) (by norm_num) (by norm_num) (by norm_num)
    (fun k hk i hi ↦ remainder_check hk hi) (η := 1 / 2 ^ 36)
    (by norm_num) (by norm_num) ha k i j
  norm_num at h ⊢
  exact h

/-- **The energy of the remainder fields of the lower family.** -/
theorem integral_norm_remainderField_sq_le {a : ℕ} (ha : a < 25) :
    ∫ x, ‖remainderField family qRowAt (21 / 200) a x‖ ^ 2 ≤
      π ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2) :=
  integral_norm_remainderField_sq_le_of_abs_le qRowAt _ (radial_top_eq_zero ha)
    (abs_remainderCoeff_le ha)

end NavierStokes.Nonuniqueness.Shifted.Lower
