/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RadialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import CAS.Analysis.SpecialFunctions.Trigonometric.MultipleAngle

/-!
# Radial pressure modes and their extra decay

The source pressure uses odd radial cosines with a compactification factor
`cos β`. An odd cosine is bounded by its frequency times `|cos β|`, so each
physical pressure mode has inverse-square decay. Its derivative has the
corresponding inverse-cubic bound away from zero.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- One physical odd-cosine pressure mode. -/
def physicalPressureRadialMode (scale : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  let β := Real.arctan (r / scale)
  Real.cos β * Real.cos ((2 * (m : ℝ) + 1) * β)

/-- The pressure radial mode is smooth for every fixed scale. -/
theorem contDiff_physicalPressureRadialMode (scale : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalPressureRadialMode scale m) := by
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Real.arctan (r / scale)) :=
    (contDiff_id.div_const scale).arctan
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦
      (2 * (m : ℝ) + 1) * Real.arctan (r / scale)) := contDiff_const.mul hβ
  exact hβ.cos.mul hγ.cos

/-- The first derivative of the physical pressure mode before simplifying its denominator. -/
theorem hasDerivAt_physicalPressureRadialMode (scale : ℝ) (m : ℕ) (r : ℝ) :
    HasDerivAt (physicalPressureRadialMode scale m)
      ((-Real.sin (Real.arctan (r / scale)) *
          Real.cos ((2 * (m : ℝ) + 1) * Real.arctan (r / scale)) -
        (2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale)) *
          Real.sin ((2 * (m : ℝ) + 1) * Real.arctan (r / scale))) *
            ((1 / scale) / (1 + (r / scale) ^ 2))) r := by
  have hβ := ((hasDerivAt_id r).div_const scale).arctan
  have hd := hβ.cos.mul ((hβ.const_mul (2 * (m : ℝ) + 1)).cos)
  convert hd using 1
  · ext t
    rfl
  · simp only [id_eq]
    ring

/-- The pressure mode has an inverse-square bound with its full physical denominator. -/
theorem abs_physicalPressureRadialMode_le {scale : ℝ} (hscale : 0 < scale)
    (m : ℕ) (r : ℝ) :
    |physicalPressureRadialMode scale m r| ≤
      (2 * (m : ℝ) + 1) * scale ^ 2 / (scale ^ 2 + r ^ 2) := by
  rw [physicalPressureRadialMode, abs_mul, abs_of_pos (Real.cos_arctan_pos _)]
  calc
    _ ≤ Real.cos (Real.arctan (r / scale)) *
        ((2 * (m : ℝ) + 1) * |Real.cos (Real.arctan (r / scale))|) :=
      mul_le_mul_of_nonneg_left (CAS.Analysis.abs_cos_odd_mul_le m _) (Real.cos_arctan_pos _).le
    _ = _ := by
      rw [abs_of_pos (Real.cos_arctan_pos _)]
      rw [show Real.cos (Real.arctan (r / scale)) *
        ((2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale))) =
          (2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale)) ^ 2 by ring]
      have hs : scale ≠ 0 := hscale.ne'
      rw [Real.cos_sq_arctan]
      field_simp

/-- The radial derivative keeps one cosine factor in its coefficient bound. -/
theorem abs_deriv_physicalPressureRadialMode_le {scale : ℝ} (hscale : 0 < scale)
    (m : ℕ) (r : ℝ) :
    |deriv (physicalPressureRadialMode scale m) r| ≤
      2 * (2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale)) *
        (scale / (scale ^ 2 + r ^ 2)) := by
  rw [(hasDerivAt_physicalPressureRadialMode scale m r).deriv,
    compactification_derivative_eq hscale.ne' r, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ scale / (scale ^ 2 + r ^ 2))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * (m : ℝ) + 1),
    abs_of_pos (Real.cos_arctan_pos _)]
  have hcos := CAS.Analysis.abs_cos_odd_mul_le m (Real.arctan (r / scale))
  rw [abs_of_pos (Real.cos_arctan_pos _)] at hcos
  calc
    _ ≤ 1 * ((2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale))) +
        ((2 * (m : ℝ) + 1) * Real.cos (Real.arctan (r / scale))) * 1 :=
      add_le_add (mul_le_mul (Real.abs_sin_le_one _) hcos (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
    _ = _ := by ring

/-- Positive radii give the inverse-cubic radial derivative bound for the pressure mode. -/
theorem abs_deriv_physicalPressureRadialMode_le_radius {scale r : ℝ}
    (hscale : 0 < scale) (hr : 0 < r) (m : ℕ) :
    |deriv (physicalPressureRadialMode scale m) r| ≤
      2 * (2 * (m : ℝ) + 1) * scale ^ 2 / (r * (scale ^ 2 + r ^ 2)) := by
  refine (abs_deriv_physicalPressureRadialMode_le hscale m r).trans ?_
  calc
    _ ≤ 2 * (2 * (m : ℝ) + 1) * (scale / r) *
        (scale / (scale ^ 2 + r ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (cos_arctan_radius_le hscale hr) (by positivity)) (by positivity)
    _ = _ := by field_simp

end NavierStokes.SpectralProfile
