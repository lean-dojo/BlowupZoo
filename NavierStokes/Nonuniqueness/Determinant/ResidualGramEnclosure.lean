/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramBlocks
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodes
public import CAS.Numerics.Tactic

/-!
# The radii and split weights of the Gram enclosures of the residual kernel

The Gram centers of the pairs `a ≤ b < 25` and the defect centers of a family of fields
(`Shifted.ResidualGrams`) have the radii `gramRad` and `defRad` at the scale `2^80`. The split
weights satisfy `0 < τ_i`, `∑ τ_i = π/2`, `|M_i| ≤ (101/100) τ_i`
and `|d_i| ≤ 4 · 10^-8 τ_i` (`splitTau_pos`, `sum_splitTau`, `abs_splitMix_le`,
`abs_splitDefect_le_global`, from the stored ratio bounds `defRatio_le_global`), and a passing entry
check encloses a Gram or defect sum given an approximation of it with its error
(`abs_sub_le_of_gramEntryOk`, `abs_sub_le_of_defEntryOk`).
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics PDE.Analysis Finset
open CAS.Analysis

/-! ### The stored centers -/

/-- The radius of every Gram enclosure, at the scale `2^80`. -/
def gramRad : ℕ := 2 ^ 31

/-- The radius of every signed defect enclosure, at the scale `2^80`. -/
def defRad : ℕ := 2 ^ 31

/-! ### The kernel checks -/

/-- The stored defect ratios are at most `47223664828696`, about `4 · 10^-8 · 2^70`. -/
theorem defRatio_le_global : ∀ i : Fin 1807, defRatio i ≤ 47223664828696 := by
  cega [batch := 256]

/-- The trapezoid weights are positive. -/
theorem splitTau_pos (i : Fin 1807) : 0 < splitTau 1806 i :=
  quarterTrapezoidWeight_pos (by norm_num) _

/-- The trapezoid weights sum to `π/2`. -/
theorem sum_splitTau : ∑ i : Fin 1807, splitTau 1806 i = Real.pi / 2 :=
  sum_quarterTrapezoidWeight (by norm_num)

/-- The mixed weights are at most `101/100` times the trapezoid weights. -/
theorem abs_splitMix_le (i : Fin 1807) :
    |splitMix (-1) 1806 i| ≤ 101 / 100 * splitTau 1806 i := by
  refine abs_splitMix_le_of_ratio i ?_
  have h : ((sinTauHi i : ℚ) : ℝ) ≤ ((101 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr (defRatio_check i).2.2
  exact h.trans_eq (by norm_num)

/-- **The defects at the nodes**: `|d_i| ≤ (ρ_i / 2^70) τ_i` with the stored `ρ_i`. -/
theorem abs_splitDefect_le (i : Fin 1807) :
    |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| ≤
      (defRatio i : ℝ) / 2 ^ 70 * splitTau 1806 i := by
  obtain ⟨h1, h2, -⟩ := defRatio_check i
  have e : (((defRatio i : ℚ) / ((2 ^ 70 : ℕ) : ℚ) : ℚ) : ℝ) = (defRatio i : ℝ) / 2 ^ 70 := by
    push_cast; ring
  refine abs_splitDefect_le_of_ratio i ?_ ?_
  · rw [← e]; exact_mod_cast h1
  · rw [← e]; exact_mod_cast h2

/-- The defects are at most `4 · 10^-8` times the trapezoid weights. -/
theorem abs_splitDefect_le_global (i : Fin 1807) :
    |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| ≤
      4 / 10 ^ 8 * splitTau 1806 i := by
  refine (abs_splitDefect_le i).trans (mul_le_mul_of_nonneg_right ?_ (splitTau_pos i).le)
  have h : (defRatio i : ℝ) ≤ 47223664828696 := by exact_mod_cast defRatio_le_global i
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The cast of the coefficient of `π` in a Gram sum. -/
theorem cast_gramCoefA (V P : ℤ) :
    (gramCoefA V P : ℝ) = ((V : ℝ) * 2 ^ 124 + P) / (4 * 1806 * 2 ^ 124) := by
  rw [gramCoefA]; push_cast; ring

/-- The cast of the constant term of a Gram sum. -/
theorem cast_gramCoefB (X : ℤ) : (gramCoefB X : ℝ) = (X : ℝ) / (2 * 1806 * 2 ^ 100) := by
  rw [gramCoefB]; push_cast; ring

/-- The cast of the error bound of a Gram sum. -/
theorem cast_gramEntryErr (EP EX : ℤ) :
    (gramEntryErr EP EX : ℝ) =
      ((piUpper : ℚ) : ℝ) * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) +
        (EX : ℝ) / (2 * 1806 * 2 ^ 100) := by
  rw [gramEntryErr]; push_cast; ring

/-- An approximation `π A - B` of `2^136 G` with error `π E₁ + E₂` and a passing entry check
enclose `G`. -/
theorem abs_sub_le_of_gramEntryOk {G : ℝ} {V P X EP EX c r : ℤ} (hEP : 0 ≤ EP)
    (hG : |2 ^ 136 * G - (Real.pi / (4 * 1806) * ((V : ℝ) + (P : ℝ) / 2 ^ 124) -
        (X : ℝ) / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) + (EX : ℝ) / (2 * 1806 * 2 ^ 100))
    (h : gramEntryOk V P X EP EX c r = true) : |G - (c : ℝ) / 2 ^ 80| ≤ (r : ℝ) / 2 ^ 80 := by
  have hq := of_decide_eq_true h
  have hR := (Rat.cast_le (K := ℝ)).mpr hq
  have e56 : (((2 ^ 56 : ℕ) : ℚ) : ℝ) = 2 ^ 56 := by norm_num
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast, e56,
    cast_gramCoefA, cast_gramCoefB, cast_gramEntryErr] at hR
  set A : ℝ := ((V : ℝ) * 2 ^ 124 + P) / (4 * 1806 * 2 ^ 124)
  set B : ℝ := (X : ℝ) / (2 * 1806 * 2 ^ 100)
  set lo : ℝ := ((piLower : ℚ) : ℝ)
  set hi : ℝ := ((piUpper : ℚ) : ℝ)
  have hπl : lo < Real.pi := piLo_lt_pi
  have hπh : Real.pi < hi := pi_lt_piHi
  have hEP' : (0 : ℝ) ≤ EP := by exact_mod_cast hEP
  have hA : Real.pi / (4 * 1806) * ((V : ℝ) + (P : ℝ) / 2 ^ 124) = Real.pi * A := by
    simp only [A]; ring
  rw [hA] at hG
  have key : 2 ^ 136 * G - (c : ℝ) * 2 ^ 56 = (2 ^ 136 * G - (Real.pi * A - B)) +
      (Real.pi - lo) * A + (lo * A - B - (c : ℝ) * 2 ^ 56) := by ring
  have h1 : |(Real.pi - lo) * A| ≤ (hi - lo) * |A| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    gcongr
  have h2 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) ≤
      hi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by
    have : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) =
        Real.pi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by ring
    rw [this]
    gcongr
  have hT : |2 ^ 136 * G - (c : ℝ) * 2 ^ 56| ≤ (r : ℝ) * 2 ^ 56 := by
    rw [key]
    refine (abs_add_three _ _ _).trans ?_
    have hs := add_le_add (add_le_add (hG.trans (add_le_add_left h2 _)) h1)
      (le_refl |lo * A - B - (c : ℝ) * 2 ^ 56|)
    refine hs.trans ?_
    linarith
  have e : G - (c : ℝ) / 2 ^ 80 = (2 ^ 136 * G - (c : ℝ) * 2 ^ 56) / 2 ^ 136 := by
    rw [eq_div_iff (by positivity)]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136), div_le_iff₀ (by positivity)]
  calc _ ≤ (r : ℝ) * 2 ^ 56 := hT
    _ = (r : ℝ) / 2 ^ 80 * 2 ^ 136 := by ring

/-- The cast of the coefficient of `π` in a defect sum. -/
theorem cast_defCoefA (P : ℤ) : (defCoefA P : ℝ) = (P : ℝ) / (4 * 1806 * 2 ^ 124) := by
  rw [defCoefA]; push_cast; ring

/-- The cast of the coefficient of `1 / π` in a defect sum. -/
theorem cast_defCoefB (Q : ℤ) :
    (defCoefB Q : ℝ) = 4 * 1806 * (Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2) := by
  rw [defCoefB]; push_cast; ring

/-- The cast of the error bound of a defect sum. -/
theorem cast_defErr (EP EQ : ℤ) :
    (defErr EP EQ : ℝ) = ((piUpper : ℚ) : ℝ) * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) +
      4 * 1806 / ((piLower : ℚ) : ℝ) * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
  rw [defErr]; push_cast; ring

/-- An approximation `π α - β / π` of `2^136 G` with error `π E₁ + E₂ / π` and a passing entry
check enclose `G`. -/
theorem abs_sub_le_of_defEntryOk {G : ℝ} {P Q EP EQ c r : ℤ} (hEP : 0 ≤ EP) (hEQ : 0 ≤ EQ)
    (hG : |2 ^ 136 * G - (Real.pi / (4 * 1806) * ((P : ℝ) / 2 ^ 124) -
        4 * 1806 / Real.pi * ((Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) +
        4 * 1806 / Real.pi * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))
    (h : defEntryOk P Q EP EQ c r = true) : |G - (c : ℝ) / 2 ^ 80| ≤ (r : ℝ) / 2 ^ 80 := by
  have hq := of_decide_eq_true h
  have hR := (Rat.cast_le (K := ℝ)).mpr hq
  have e56 : (((2 ^ 56 : ℕ) : ℚ) : ℝ) = 2 ^ 56 := by norm_num
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_abs,
    Rat.cast_intCast, Rat.cast_one, e56, cast_defCoefA, cast_defCoefB, cast_defErr] at hR
  set α : ℝ := (P : ℝ) / (4 * 1806 * 2 ^ 124)
  set β : ℝ := 4 * 1806 * (Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)
  set lo : ℝ := ((piLower : ℚ) : ℝ)
  set hi : ℝ := ((piUpper : ℚ) : ℝ)
  have hπl : lo < Real.pi := piLo_lt_pi
  have hπh : Real.pi < hi := pi_lt_piHi
  have hlo : 0 < lo := piLo_pos
  have hπ := Real.pi_pos
  have hEP' : (0 : ℝ) ≤ EP := by exact_mod_cast hEP
  have hEQ' : (0 : ℝ) ≤ EQ := by exact_mod_cast hEQ
  have hA : Real.pi / (4 * 1806) * ((P : ℝ) / 2 ^ 124) -
      4 * 1806 / Real.pi * ((Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
        Real.pi * α - β / Real.pi := by
    simp only [α, β]
    field_simp
  rw [hA] at hG
  have key : 2 ^ 136 * G - (c : ℝ) * 2 ^ 56 = (2 ^ 136 * G - (Real.pi * α - β / Real.pi)) +
      (Real.pi - lo) * α - β * (1 / Real.pi - 1 / lo) + (lo * α - β / lo - (c : ℝ) * 2 ^ 56) := by
    field_simp
    ring
  have h1 : |(Real.pi - lo) * α| ≤ (hi - lo) * |α| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    gcongr
  have h1' : |β * (1 / Real.pi - 1 / lo)| ≤ |β| * (1 / lo - 1 / hi) := by
    have hd : 1 / Real.pi - 1 / lo < 0 := by
      rw [sub_neg]
      exact one_div_lt_one_div_of_lt hlo hπl
    rw [abs_mul, abs_of_neg hd]
    have : 1 / hi ≤ 1 / Real.pi := (one_div_lt_one_div_of_lt hπ hπh).le
    gcongr
    linarith
  have h2 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) ≤
      hi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by
    have : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) =
        Real.pi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by ring
    rw [this]
    gcongr
  have h3 : 4 * 1806 / Real.pi * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) ≤
      4 * 1806 / lo * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
    gcongr
  have hT : |2 ^ 136 * G - (c : ℝ) * 2 ^ 56| ≤ (r : ℝ) * 2 ^ 56 := by
    rw [key]
    have h4 := abs_add_le ((2 ^ 136 * G - (Real.pi * α - β / Real.pi)) + (Real.pi - lo) * α -
      β * (1 / Real.pi - 1 / lo)) (lo * α - β / lo - (c : ℝ) * 2 ^ 56)
    have h5 := abs_sub ((2 ^ 136 * G - (Real.pi * α - β / Real.pi)) + (Real.pi - lo) * α)
      (β * (1 / Real.pi - 1 / lo))
    have h6 := abs_add_le (2 ^ 136 * G - (Real.pi * α - β / Real.pi)) ((Real.pi - lo) * α)
    linarith
  have e : G - (c : ℝ) / 2 ^ 80 = (2 ^ 136 * G - (c : ℝ) * 2 ^ 56) / 2 ^ 136 := by
    rw [eq_div_iff (by positivity)]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136), div_le_iff₀ (by positivity)]
  calc _ ≤ (r : ℝ) * 2 ^ 56 := hT
    _ = (r : ℝ) / 2 ^ 80 * 2 ^ 136 := by ring

end NavierStokes.Nonuniqueness.Determinant
