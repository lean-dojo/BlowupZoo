/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialPhysical
public import NavierStokes.Nonuniqueness.Profile.RadialBounds
public import NavierStokes.Nonuniqueness.Profile.PressureRadial

/-!
# Bounds for the mixed radial eigenfunction basis

The frequency `2m+2` bounds both radial branches. Their vanishing at the outer
compactification endpoint retains an additional cosine factor, so velocity
values have inverse-square decay. Coarse first derivative bounds already suffice
for whole-space gradient energy after the Cartesian angular normalization.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open scoped BigOperators

/-- Conservative frequency moments, covering odd cosines and even sines together. -/
def radialCoefficientBudget {M : ℕ} (c : Fin M → ℝ) (k : ℕ) : ℝ :=
  ∑ m, |c m| * (2 * (m : ℝ) + 2) ^ k

/-- Every mixed radial budget is nonnegative. -/
theorem radialCoefficientBudget_nonneg {M : ℕ} (c : Fin M → ℝ) (k : ℕ) :
    0 ≤ radialCoefficientBudget c k := by
  apply Finset.sum_nonneg
  intro m _
  positivity

/-- Both source branches retain an outer-endpoint cosine factor. -/
theorem abs_radialMode_le_cos (l m : ℕ) (β : ℝ) :
    |radialMode l m β| ≤ (2 * (m : ℝ) + 2) * |Real.cos β| := by
  by_cases hl : l = 0
  · simp only [radialMode, hl, ite_true, oddCosineMode]
    exact (CAS.Analysis.abs_cos_odd_mul_le m β).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · simp only [radialMode, hl, ite_false]
    exact CAS.Analysis.abs_sin_even_mul_le m β

/-- Each compactified source mode has absolute value at most one. -/
theorem abs_radialMode_le_one (l m : ℕ) (β : ℝ) : |radialMode l m β| ≤ 1 := by
  by_cases hl : l = 0
  · simpa only [radialMode, hl, ite_true, oddCosineMode] using Real.abs_cos_le_one _
  · simpa only [radialMode, hl, ite_false, evenSineMode] using Real.abs_sin_le_one _

/-- The conservative frequency bounds the first derivative of either branch. -/
theorem abs_radialModeDerivative_le (l m : ℕ) (β : ℝ) :
    |radialModeDerivative l m β| ≤ 2 * (m : ℝ) + 2 := by
  by_cases hl : l = 0
  · simp only [radialModeDerivative, hl, ite_true, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (by linarith)
  · simp only [radialModeDerivative, hl, ite_false, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Absolute summation bounds the finite compactified radial evaluator. -/
theorem abs_radialEvaluation_le {M : ℕ} (l : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    |radialEvaluation M l β c| ≤ radialCoefficientBudget c 0 := by
  change |∑ m, c m * radialMode l m β| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m _
  simpa only [abs_mul, pow_zero, mul_one] using
    mul_le_mul_of_nonneg_left (abs_radialMode_le_one l m β) (abs_nonneg (c m))

/-- Endpoint cancellation gives an extra cosine factor in the full finite expansion. -/
theorem abs_radialEvaluation_le_cos {M : ℕ} (l : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    |radialEvaluation M l β c| ≤ radialCoefficientBudget c 1 * |Real.cos β| := by
  change |∑ m, c m * radialMode l m β| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [radialCoefficientBudget, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  simpa only [abs_mul, pow_one, mul_assoc] using
    mul_le_mul_of_nonneg_left (abs_radialMode_le_cos l m β) (abs_nonneg (c m))

/-- Frequency moments bound the first derivative of the compactified evaluator. -/
theorem abs_deriv_radialEvaluation_le {M : ℕ} (l : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    |deriv (fun t ↦ radialEvaluation M l t c) β| ≤ radialCoefficientBudget c 1 := by
  rw [(hasDerivAt_radialEvaluation M l c β).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m _
  simpa only [abs_mul, pow_one] using mul_le_mul_of_nonneg_left
    (abs_radialModeDerivative_le l m β) (abs_nonneg (c m))

/-- The physical radial evaluator retains its compactification multiplier. -/
theorem abs_physicalRadialMode_le {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) (r : ℝ) :
    |physicalRadialMode scale l c r| ≤
      Real.cos (Real.arctan (r / scale)) * radialCoefficientBudget c 0 := by
  rw [physicalRadialMode, abs_mul, abs_of_pos (Real.cos_arctan_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_radialEvaluation_le l c _) (Real.cos_arctan_pos _).le

/-- Both source branches have inverse-square physical value decay. -/
theorem abs_physicalRadialMode_le_cos_sq {M : ℕ}
    (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) (r : ℝ) :
    |physicalRadialMode scale l c r| ≤
      Real.cos (Real.arctan (r / scale)) ^ 2 * radialCoefficientBudget c 1 := by
  rw [physicalRadialMode, abs_mul, abs_of_pos (Real.cos_arctan_pos _)]
  have h := mul_le_mul_of_nonneg_left (abs_radialEvaluation_le_cos l c (Real.arctan (r / scale)))
    (Real.cos_arctan_pos (r / scale)).le
  rw [abs_of_pos (Real.cos_arctan_pos _)] at h
  convert h using 1
  ring

/-- A coarse positive-radius value bound used in Cartesian derivative estimates. -/
theorem abs_physicalRadialMode_le_inv_radius {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (l : ℕ) (c : Fin M → ℝ) :
    |physicalRadialMode scale l c r| ≤ scale * radialCoefficientBudget c 0 / r := by
  refine (abs_physicalRadialMode_le scale l c r).trans ?_
  have h := mul_le_mul_of_nonneg_right (cos_arctan_radius_le hscale hr)
    (radialCoefficientBudget_nonneg c 0)
  convert h using 1
  ring

/-- The first physical radial derivative has a uniform inverse-square tail bound. -/
theorem abs_deriv_physicalRadialMode_le_inv_radius_sq {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (l : ℕ) (c : Fin M → ℝ) :
    |deriv (physicalRadialMode scale l c) r| ≤
      scale * (radialCoefficientBudget c 0 + radialCoefficientBudget c 1) / r ^ 2 := by
  have hinner : |-Real.sin (Real.arctan (r / scale)) *
        radialEvaluation M l (Real.arctan (r / scale)) c +
      Real.cos (Real.arctan (r / scale)) *
        deriv (fun t ↦ radialEvaluation M l t c) (Real.arctan (r / scale))| ≤
      radialCoefficientBudget c 0 + radialCoefficientBudget c 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
        (by simpa using abs_radialEvaluation_le l c (Real.arctan (r / scale)))
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
        (by simpa using abs_deriv_radialEvaluation_le l c (Real.arctan (r / scale)))
  rw [(hasDerivAt_physicalRadialMode scale l c r).deriv,
    compactification_derivative_eq hscale.ne' r, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ scale / (scale ^ 2 + r ^ 2))]
  refine (mul_le_mul_of_nonneg_right hinner (by positivity)).trans ?_
  calc
    _ ≤ (radialCoefficientBudget c 0 + radialCoefficientBudget c 1) * (scale / r ^ 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hscale.le (sq_pos_of_pos hr) (by nlinarith))
        (add_nonneg (radialCoefficientBudget_nonneg c 0) (radialCoefficientBudget_nonneg c 1))
    _ = _ := by ring

end NavierStokes.SpectralProfile.Eigenpair
