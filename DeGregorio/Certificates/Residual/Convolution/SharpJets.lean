/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds

/-!
# Sharp whole-panel bounds from the integer source controls

The second jet is affine. Bounding its two coefficients together preserves
the small panel width even where the cubic coefficient is large near the
support endpoint. The first jet needs only the coefficient bounds of the source table.
`sharpSource_checked` states that every panel passes the integer source controls.
-/

@[expose] public section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (sourceNumerator sourceDenominator sourceDenominator_pos sourceNumerator_eq
    sourceCoefficient_le sourceBound abs_sub_referenceMidpoint_le
    candidateCenteredCoefficients_one candidateCenteredCoefficients_two)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The first source jet stays within `1.002` on every closed paper panel. -/
theorem abs_candidate_first_jet_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).derivative.eval x| ≤ 501 / 500 := by
  have hbound {a b c t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
      (hc : |c| ≤ 28) (ht : |t| ≤ 1 / 1600) :
      |a + 2 * b * t + 3 * c * t ^ 2| ≤ 501 / 500 := by
    cega
  have hsum (a : Fin 4 → ℚ) (t : ℝ) :
      (∑ r : Fin 4, ((![a 1, 2 * a 2, 3 * a 3, 0] r : ℚ) : ℝ) * t ^ r.val) =
        (a 1 : ℝ) + 2 * (a 2 : ℝ) * t + 3 * (a 3 : ℝ) * t ^ 2 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, pow_zero, pow_one,
      mul_one, zero_mul, add_zero]
  have h1 : |(candidateCenteredCoefficients 0 i 1 : ℝ)| ≤ 1 := by
    exact_mod_cast sourceCoefficient_le 1 i
  have h2 : |(candidateCenteredCoefficients 0 i 2 : ℝ)| ≤ 1 := by
    exact_mod_cast sourceCoefficient_le 2 i
  have h3 : |(candidateCenteredCoefficients 0 i 3 : ℝ)| ≤ 28 := by
    exact_mod_cast sourceCoefficient_le 3 i
  have ht := abs_sub_referenceMidpoint_le i hx
  have he := candidateCenteredCoefficients_sound 1 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_one, sub_add_cancel, candidateCenteredCoefficients_one] at he
  rw [hsum] at he
  rw [he]
  exact hbound h1 h2 h3 ht

/-- Every panel of the paper mesh passes the integer source controls `sharpSourceCheck`, the
first component of the remainder table `RemainderBounds.remainder_checked`. -/
theorem sharpSource_checked (i : Fin 8000) : sharpSourceCheck i.val = true := by
  have h := RemainderBounds.remainder_checked i
  simp only [remainderCheck, Bool.and_eq_true] at h
  exact h.1

/-- The integer source predicate bounds the constant coefficient sharply. -/
private theorem source_zero_le_of_checked (i : Fin 8000) (hi : sharpSourceCheck i.val = true) :
    |(candidateCenteredCoefficients 0 i 0 : ℝ)| ≤ 3009 / 1000 := by
  have hc : 1000 * |sourceNumerator 0 i.val| ≤ 3009 * (sourceDenominator : ℤ) :=
    (of_decide_eq_true hi).1
  have hd : (0 : ℚ) < sourceDenominator := by exact_mod_cast sourceDenominator_pos
  have hc' : (1000 : ℚ) * |(sourceNumerator 0 i.val : ℚ)| ≤
      3009 * (sourceDenominator : ℚ) := by exact_mod_cast hc
  have h : |candidateCenteredCoefficients 0 i 0| ≤ 3009 / 1000 := by
    rw [sourceNumerator_eq, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    linarith
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr h

/-- The coefficient bounds control a cubic within half a paper panel. -/
private theorem abs_cubic_le_of_coefficient_bounds {a b c d t : ℝ}
    (ha : |a| ≤ 3009 / 1000) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 28)
    (ht : |t| ≤ 1 / 1600) :
    |a + b * t + c * t ^ 2 + d * t ^ 3| ≤ 301 / 100 := by
  calc
    _ ≤ |a + b * t| + |c * t ^ 2| + |d * t ^ 3| :=
      (abs_add_le (a + b * t + c * t ^ 2) (d * t ^ 3)).trans
        (add_le_add (abs_add_le (a + b * t) (c * t ^ 2)) le_rfl)
    _ ≤ |a| + |b * t| + |c * t ^ 2| + |d * t ^ 3| :=
      add_le_add (add_le_add (abs_add_le a (b * t)) le_rfl) le_rfl
    _ = |a| + |b| * |t| + |c| * |t| ^ 2 + |d| * |t| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ 3009 / 1000 + 1 * (1 / 1600) + 1 * (1 / 1600) ^ 2 +
        28 * (1 / 1600) ^ 3 := by
      gcongr
    _ ≤ 301 / 100 := by norm_num

/-- The cubic value is bounded throughout its panel, including both endpoints. -/
theorem abs_candidate_jet_le_of_checked (i : Fin 8000)
    (hi : sharpSourceCheck i.val = true) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| ≤ 301 / 100 := by
  have h0 := source_zero_le_of_checked i hi
  have h1 : |(candidateCenteredCoefficients 0 i 1 : ℝ)| ≤ 1 := by
    exact_mod_cast sourceCoefficient_le 1 i
  have h2 : |(candidateCenteredCoefficients 0 i 2 : ℝ)| ≤ 1 := by
    exact_mod_cast sourceCoefficient_le 2 i
  have h3 : |(candidateCenteredCoefficients 0 i 3 : ℝ)| ≤ 28 := by
    exact_mod_cast sourceCoefficient_le 3 i
  have ht := abs_sub_referenceMidpoint_le i hx
  have he := candidateCenteredCoefficients_sound 0 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_zero_apply, sub_add_cancel, Fin.sum_univ_four,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl,
    pow_zero, pow_one, mul_one] at he
  rw [he]
  exact abs_cubic_le_of_coefficient_bounds h0 h1 h2 h3 ht

/-- Joint control of the second-jet coefficients gives the sharp panel bound `0.52`. -/
theorem abs_candidate_second_jet_le_of_checked (i : Fin 8000)
    (hi : sharpSourceCheck i.val = true) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x| ≤
      13 / 25 := by
  have hc := (of_decide_eq_true hi).2
  have hd : (0 : ℚ) < sourceDenominator := by exact_mod_cast sourceDenominator_pos
  have hc' : (3200 : ℚ) * |(sourceNumerator 2 i.val : ℚ)| +
      6 * |(sourceNumerator 3 i.val : ℚ)| ≤ 832 * (sourceDenominator : ℚ) := by
    exact_mod_cast hc
  have hq : 3200 * |candidateCenteredCoefficients 0 i 2| +
      6 * |candidateCenteredCoefficients 0 i 3| ≤ 832 := by
    rw [sourceNumerator_eq, sourceNumerator_eq, abs_div, abs_div, abs_of_pos hd,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (div_le_iff₀ hd).mpr hc'
  have hcoeff : (3200 : ℝ) * |(candidateCenteredCoefficients 0 i 2 : ℝ)| +
      6 * |(candidateCenteredCoefficients 0 i 3 : ℝ)| ≤ 832 := by exact_mod_cast hq
  have he := candidateCenteredCoefficients_sound 2 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sub_add_cancel,
    Fin.sum_univ_four, candidateCenteredCoefficients_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, pow_zero, pow_one,
    mul_one, zero_mul, add_zero] at he
  rw [he]
  have ht := abs_sub_referenceMidpoint_le i hx
  have htriangle := abs_add_le (2 * (candidateCenteredCoefficients 0 i 2 : ℝ))
    (6 * (candidateCenteredCoefficients 0 i 3 : ℝ) * (x - (referenceMidpointQ i : ℝ)))
  norm_num only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htriangle
  have hprod := mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ 6 * |(candidateCenteredCoefficients 0 i 3 : ℝ)| by positivity)
  linarith

end DeGregorio.Certificates.Residual.Convolution
