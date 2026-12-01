/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PressureRadial

/-!
# Cancellation in the self-similar radial drift

For the odd sine velocity basis, the leading inverse-radius tail cancels in
`F + r F'`. The odd cosine in the compactified derivative supplies one more
cosine factor, giving inverse-cubic drift decay.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Odd radial cosines give an additional compactification factor in the sine derivative. -/
theorem abs_deriv_oddSineEvaluation_le_cos {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    |deriv (fun t ↦ oddSineEvaluation M t c) β| ≤
      radialCoefficientBudget c 2 * |Real.cos β| := by
  rw [(hasDerivAt_oddSineEvaluation M c β).deriv]
  unfold radialCoefficientBudget
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hfreq : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hfreq]
  exact (mul_le_mul_of_nonneg_left (CAS.Analysis.abs_cos_odd_mul_le m β)
    (mul_nonneg (abs_nonneg _) hfreq)).trans_eq (by ring)

/-- Exact radial drift cancellation after the arctangent change of variable. -/
theorem physicalRadialMode_add_radius_mul_deriv {M : ℕ}
    (scale : ℝ) (c : Fin M → ℝ) (r : ℝ) :
    physicalRadialMode scale c r + r * deriv (physicalRadialMode scale c) r =
      Real.cos (Real.arctan (r / scale)) ^ 3 *
        oddSineEvaluation M (Real.arctan (r / scale)) c +
      Real.sin (Real.arctan (r / scale)) * Real.cos (Real.arctan (r / scale)) ^ 2 *
        deriv (fun t ↦ oddSineEvaluation M t c) (Real.arctan (r / scale)) := by
  let β := Real.arctan (r / scale)
  let δ := (1 / scale) / (1 + (r / scale) ^ 2)
  have hδ : r * δ = Real.sin β * Real.cos β :=
    physical_radius_mul_compactification_derivative scale r
  have hsq := Real.sin_sq_add_cos_sq β
  rw [(hasDerivAt_physicalRadialMode scale c r).deriv]
  change Real.cos β * oddSineEvaluation M β c +
      r * ((-Real.sin β * oddSineEvaluation M β c +
        Real.cos β * deriv (fun t ↦ oddSineEvaluation M t c) β) * δ) = _
  rw [show r * ((-Real.sin β * oddSineEvaluation M β c +
      Real.cos β * deriv (fun t ↦ oddSineEvaluation M t c) β) * δ) =
      (r * δ) * (-Real.sin β * oddSineEvaluation M β c +
        Real.cos β * deriv (fun t ↦ oddSineEvaluation M t c) β) by ring, hδ]
  dsimp only [β] at hsq ⊢
  nlinarith [congrArg (fun a : ℝ ↦ a * Real.cos (Real.arctan (r / scale)) *
    oddSineEvaluation M (Real.arctan (r / scale)) c) hsq]

/-- A full finite velocity radial mode has inverse-cubic compactification drift decay. -/
theorem abs_physicalRadialMode_add_radius_mul_deriv_le {M : ℕ}
    (scale : ℝ) (c : Fin M → ℝ) (r : ℝ) :
    |physicalRadialMode scale c r + r * deriv (physicalRadialMode scale c) r| ≤
      (radialCoefficientBudget c 0 + radialCoefficientBudget c 2) *
        Real.cos (Real.arctan (r / scale)) ^ 3 := by
  let β := Real.arctan (r / scale)
  have hc : 0 < Real.cos β := Real.cos_arctan_pos _
  rw [physicalRadialMode_add_radius_mul_deriv]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ Real.cos β ^ 3 * radialCoefficientBudget c 0 +
        1 * Real.cos β ^ 2 * (radialCoefficientBudget c 2 * Real.cos β) := by
      apply add_le_add
      · rw [abs_mul, abs_pow, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left (abs_oddSineEvaluation_le c β) (by positivity)
      · rw [abs_mul, abs_mul, abs_pow, abs_of_pos hc]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one β) (sq_nonneg _))
          (by simpa only [abs_of_pos hc] using abs_deriv_oddSineEvaluation_le_cos c β)
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

end NavierStokes.SpectralProfile
