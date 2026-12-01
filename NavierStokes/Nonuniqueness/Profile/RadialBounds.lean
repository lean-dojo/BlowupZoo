/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RadialPhysical

/-!
# Quantitative bounds for the compactified radial expansion

Absolute coefficient sums control the finite sine expansion and its first
derivative. The physical compactification retains its exact radial
denominators, giving bounds that decay at infinity. These estimates apply to
the reconstructed polar coefficients as well as the radial and swirl inputs;
they do not assume numerical residual or compensation estimates.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- The absolute coefficient sum weighted by the `k`th power of radial frequency. -/
def radialCoefficientBudget {M : ℕ} (c : Fin M → ℝ) (k : ℕ) : ℝ :=
  ∑ m, |c m| * (2 * (m : ℝ) + 1) ^ k

/-- Every derivative budget is nonnegative, including an empty expansion. -/
theorem radialCoefficientBudget_nonneg {M : ℕ} (c : Fin M → ℝ) (k : ℕ) :
    0 ≤ radialCoefficientBudget c k := by
  apply Finset.sum_nonneg
  intro m _
  positivity

/-- Absolute summation bounds the compactified sine expansion on the whole real line. -/
theorem abs_oddSineEvaluation_le {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    |oddSineEvaluation M β c| ≤ radialCoefficientBudget c 0 := by
  change |∑ m, c m * Real.sin ((2 * (m : ℝ) + 1) * β)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m _
  simpa only [abs_mul, pow_zero, mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg (c m))

/-- The first compactified derivative is bounded by the first frequency budget. -/
theorem abs_deriv_oddSineEvaluation_le {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    |deriv (fun t ↦ oddSineEvaluation M t c) β| ≤ radialCoefficientBudget c 1 := by
  rw [(hasDerivAt_oddSineEvaluation M c β).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m _
  have hfreq : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  simpa only [abs_mul, abs_of_nonneg hfreq, pow_one, mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((2 * (m : ℝ) + 1) * β))
      (mul_nonneg (abs_nonneg (c m)) hfreq)

/-- The radial compactification derivative with its physical denominator. -/
theorem compactification_derivative_eq {scale : ℝ} (hscale : scale ≠ 0) (r : ℝ) :
    (1 / scale) / (1 + (r / scale) ^ 2) = scale / (scale ^ 2 + r ^ 2) := by
  have hden : 0 < scale ^ 2 + r ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hscale) (sq_nonneg r)
  field_simp

/-- A physical radial mode is bounded by its exact compactification factor. -/
theorem abs_physicalRadialMode_le {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (r : ℝ) :
    |physicalRadialMode scale c r| ≤
      Real.cos (Real.arctan (r / scale)) * radialCoefficientBudget c 0 := by
  rw [physicalRadialMode, abs_mul, abs_of_pos (Real.cos_arctan_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_oddSineEvaluation_le c _)
    (Real.cos_arctan_pos _).le

/-- The derivative of the compactified physical coefficient is controlled by
the zeroth and first frequency budgets. -/
theorem abs_compactifiedRadialDerivative_le {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    |-Real.sin β * oddSineEvaluation M β c +
      Real.cos β * deriv (fun t ↦ oddSineEvaluation M t c) β| ≤
        radialCoefficientBudget c 0 + radialCoefficientBudget c 1 := by
  refine (abs_add_le _ _).trans ?_
  apply add_le_add
  · rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      (by simpa using abs_oddSineEvaluation_le c β)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa using abs_deriv_oddSineEvaluation_le c β)

/-- The first physical derivative retains a denominator of order `r²`. -/
theorem abs_deriv_physicalRadialMode_le {M : ℕ} {scale : ℝ} (hscale : 0 < scale)
    (c : Fin M → ℝ) (r : ℝ) :
    |deriv (physicalRadialMode scale c) r| ≤
      (radialCoefficientBudget c 0 + radialCoefficientBudget c 1) *
        (scale / (scale ^ 2 + r ^ 2)) := by
  rw [(hasDerivAt_physicalRadialMode scale c r).deriv,
    compactification_derivative_eq hscale.ne' r, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ scale / (scale ^ 2 + r ^ 2))]
  exact mul_le_mul_of_nonneg_right (abs_compactifiedRadialDerivative_le c _)
    (by positivity)

/-- Positive radii give the inverse-radius bound for the compactification factor. -/
theorem cos_arctan_radius_le {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) :
    Real.cos (Real.arctan (r / scale)) ≤ scale / r := by
  have hsin : Real.sin (Real.arctan (r / scale)) =
      (r / scale) * Real.cos (Real.arctan (r / scale)) := by
    have h := Real.tan_arctan (r / scale)
    rw [Real.tan_eq_sin_div_cos] at h
    exact (div_eq_iff (Real.cos_arctan_pos _).ne').mp h
  apply (le_div_iff₀ hr).mpr
  calc
    _ = scale * Real.sin (Real.arctan (r / scale)) := by
      rw [hsin]
      field_simp
    _ ≤ scale * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) hscale.le
    _ = scale := mul_one _

/-- The physical radial modes decay like inverse radius with an explicit coefficient sum. -/
theorem abs_physicalRadialMode_le_inv_radius {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (c : Fin M → ℝ) :
    |physicalRadialMode scale c r| ≤ scale * radialCoefficientBudget c 0 / r := by
  refine (abs_physicalRadialMode_le scale c r).trans ?_
  calc
    _ ≤ (scale / r) * radialCoefficientBudget c 0 :=
      mul_le_mul_of_nonneg_right (cos_arctan_radius_le hscale hr)
        (radialCoefficientBudget_nonneg c 0)
    _ = _ := by ring

/-- The physical first derivative decays like inverse radius squared. -/
theorem abs_deriv_physicalRadialMode_le_inv_radius_sq {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (c : Fin M → ℝ) :
    |deriv (physicalRadialMode scale c) r| ≤
      scale * (radialCoefficientBudget c 0 + radialCoefficientBudget c 1) / r ^ 2 := by
  refine (abs_deriv_physicalRadialMode_le hscale c r).trans ?_
  calc
    _ ≤ (radialCoefficientBudget c 0 + radialCoefficientBudget c 1) * (scale / r ^ 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hscale.le (sq_pos_of_pos hr)
          (le_add_of_nonneg_left (sq_nonneg scale)))
        (add_nonneg (radialCoefficientBudget_nonneg c 0) (radialCoefficientBudget_nonneg c 1))
    _ = _ := by ring

end NavierStokes.SpectralProfile
