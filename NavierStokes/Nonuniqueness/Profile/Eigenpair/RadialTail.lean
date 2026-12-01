/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialBounds

/-!
# Radial tails retaining the eigenfunction's endpoint cancellation

The extra cosine factor at the outer endpoint gives inverse-square values
and inverse-cube first derivatives of both mixed radial branches.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-- Endpoint cancellation gives the full inverse-square radial value bound. -/
theorem abs_physicalRadialMode_le_inv_radius_sq {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (l : ℕ) (c : Fin M → ℝ) :
    |physicalRadialMode scale l c r| ≤ scale ^ 2 * radialCoefficientBudget c 1 / r ^ 2 := by
  refine (abs_physicalRadialMode_le_cos_sq scale l c r).trans ?_
  have hcos := (sq_le_sq₀ (Real.cos_arctan_pos _).le (by positivity :
    0 ≤ scale / r)).mpr (cos_arctan_radius_le hscale hr)
  calc
    _ ≤ (scale / r) ^ 2 * radialCoefficientBudget c 1 :=
      mul_le_mul_of_nonneg_right hcos (radialCoefficientBudget_nonneg c 1)
    _ = _ := by ring

/-- Retaining the same endpoint factor sharpens the radial derivative to inverse cube. -/
theorem abs_deriv_physicalRadialMode_le_inv_radius_cube {M : ℕ} {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (l : ℕ) (c : Fin M → ℝ) :
    |deriv (physicalRadialMode scale l c) r| ≤
      2 * scale ^ 2 * radialCoefficientBudget c 1 / r ^ 3 := by
  let β := Real.arctan (r / scale)
  let A := radialCoefficientBudget c 1
  have hA : 0 ≤ A := radialCoefficientBudget_nonneg c 1
  have hcos : 0 < Real.cos β := Real.cos_arctan_pos _
  have hf : |radialEvaluation M l β c| ≤ A * Real.cos β := by
    simpa only [abs_of_pos hcos] using abs_radialEvaluation_le_cos l c β
  have hinner : |-Real.sin β * radialEvaluation M l β c +
      Real.cos β * deriv (fun t ↦ radialEvaluation M l t c) β| ≤
      2 * A * Real.cos β := by
    calc
      _ ≤ |Real.sin β| * |radialEvaluation M l β c| +
          Real.cos β * |deriv (fun t ↦ radialEvaluation M l t c) β| := by
        simpa only [abs_mul, abs_neg, abs_of_pos hcos] using abs_add_le
          (-Real.sin β * radialEvaluation M l β c)
          (Real.cos β * deriv (fun t ↦ radialEvaluation M l t c) β)
      _ ≤ 1 * (A * Real.cos β) + Real.cos β * A :=
        add_le_add
          (mul_le_mul (Real.abs_sin_le_one _) hf (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left (abs_deriv_radialEvaluation_le l c β) hcos.le)
      _ = _ := by ring
  rw [(hasDerivAt_physicalRadialMode scale l c r).deriv,
    compactification_derivative_eq hscale.ne' r, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ scale / (scale ^ 2 + r ^ 2))]
  calc
    _ ≤ (2 * A * Real.cos β) * (scale / (scale ^ 2 + r ^ 2)) :=
      mul_le_mul_of_nonneg_right hinner (by positivity)
    _ ≤ (2 * A * (scale / r)) * (scale / r ^ 2) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (cos_arctan_radius_le hscale hr) (by positivity))
        (div_le_div_of_nonneg_left hscale.le (sq_pos_of_pos hr) (by nlinarith))
        (by positivity) (by positivity)
    _ = _ := by dsimp [A]; field_simp

end NavierStokes.SpectralProfile.Eigenpair
