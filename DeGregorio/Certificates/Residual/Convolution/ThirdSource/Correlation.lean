/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Norms
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds

/-!
# Correlated bounds for the profile and its third jet

The cubic is small on the panels where its third derivative is large.
One integer predicate bounds their product throughout a panel by bounding the
centered cubic on its exact radius. It uses the existing frozen coefficients
and stores no additional numerical samples.
-/

@[expose] public section

open Set DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open scoped BigOperators

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- The centered cubic's absolute coefficient envelope at one half mesh width. -/
def profileEnvelope (i : Fin 8000) : ℚ :=
  ∑ r : Fin 4, |candidateCenteredCoefficients 0 i r| * (1 / 1600) ^ r.val

/-- Check the whole-panel product bound using exact signed source numerators. -/
def correlationCheck (i _value : ℕ) : Bool :=
  if i < 8000 then
    decide (25 *
      (|sourceNumerator 0 i| * 1600 ^ 3 + |sourceNumerator 1 i| * 1600 ^ 2 +
        |sourceNumerator 2 i| * 1600 + |sourceNumerator 3 i|) *
      6 * |sourceNumerator 3 i| ≤ 7 * (sourceDenominator : ℤ) ^ 2 * 1600 ^ 3)
  else true

/-- The finite coefficient envelope controls the cubic on every closed panel. -/
private theorem abs_panel_le_profileEnvelope (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| ≤ (profileEnvelope i : ℝ) := by
  have he := candidateCenteredCoefficients_sound 0 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_zero_apply, sub_add_cancel] at he
  rw [he]
  simp only [profileEnvelope, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, Rat.cast_pow,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_referenceMidpoint_le i hx) r.val) (abs_nonneg _)

/-- The integer correlation predicate bounds the rational envelope times the third jet. -/
private theorem profileEnvelope_mul_third_le_of_checked (i : Fin 8000)
    (hi : correlationCheck i.val 0 = true) :
    profileEnvelope i * |candidateCenteredCoefficients 3 i 0| ≤ 7 / 25 := by
  have hc := hi
  simp only [correlationCheck, i.isLt, ↓reduceIte, decide_eq_true_eq] at hc
  have hq : (25 : ℚ) *
      (|(sourceNumerator 0 i.val : ℚ)| * 1600 ^ 3 +
        |(sourceNumerator 1 i.val : ℚ)| * 1600 ^ 2 +
        |(sourceNumerator 2 i.val : ℚ)| * 1600 + |(sourceNumerator 3 i.val : ℚ)|) *
      6 * |(sourceNumerator 3 i.val : ℚ)| ≤
        7 * (sourceDenominator : ℚ) ^ 2 * 1600 ^ 3 := by exact_mod_cast hc
  have hd : (0 : ℚ) < sourceDenominator := by exact_mod_cast sourceDenominator_pos
  simp only [profileEnvelope, Fin.sum_univ_four, candidateCenteredCoefficients_three,
    Matrix.cons_val_zero, sourceNumerator_eq, abs_mul, abs_div, abs_of_pos hd,
    abs_of_pos (by norm_num : (0 : ℚ) < 6)]
  norm_num [sourceDenominator, GlobalReplay.denominator] at hq ⊢
  nlinarith

/-- The checked product bound holds throughout the continuum panel, not just at its midpoint. -/
theorem abs_panel_mul_third_le_of_checked (i : Fin 8000)
    (hi : correlationCheck i.val 0 = true) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x| ≤
        7 / 25 := by
  rw [abs_mul, third_jet_eval]
  have h := mul_le_mul_of_nonneg_right (abs_panel_le_profileEnvelope i hx)
    (abs_nonneg (candidateCenteredCoefficients 3 i 0 : ℝ))
  apply h.trans
  have hq := (Rat.cast_le (K := ℝ)).mpr (profileEnvelope_mul_third_le_of_checked i hi)
  simpa only [Rat.cast_mul, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hq

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
