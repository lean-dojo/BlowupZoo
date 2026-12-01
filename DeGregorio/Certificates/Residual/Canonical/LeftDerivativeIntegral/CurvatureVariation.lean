/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Deriv.InverseSqrtModulus
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.JumpVariation
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.VelocityPrimitive
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.ThirdVelocityBounds
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Curvature variation and the divided second velocity jet

FTC combines the bounded regular third jet with the jump-logarithm
primitive. The weighted FTC leaves an integrable inverse-square-root majorant
for the second divided velocity derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- Velocity curvature has a quantitative half-cell displacement bound. -/
theorem abs_candidateVelocityCurvature_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) (hm : m ∈ Icc (0 : ℝ) 5)
    (hxm : |x - m| ≤ 1 / 1600) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m| ≤
        (11 / 10) * |x - m| + 1 / 10 ^ 8 := by
  have hs : uIcc m x ⊆ Icc (0 : ℝ) 5 := uIcc_subset_Icc hm hx
  have hr : IntervalIntegrable candidateRegularThirdVelocity volume m x :=
    (continuousOn_candidateRegularThirdVelocity_left_half.mono hs).intervalIntegrable
  have he : IntervalIntegrable candidateThirdBoundaryError volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      (memLp_candidateThirdBoundaryError.integrable (by norm_num))
  have hs10 : uIcc m x ⊆ uIcc (0 : ℝ) 10 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact hs.trans (Icc_subset_Icc le_rfl (by norm_num))
  have hj := (he.mono_set hs10).div_const Real.pi
  have hb : |∫ y in m..x, candidateRegularThirdVelocity y| ≤ (11 / 10) * |x - m| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := x)
        (fun y hy ↦ show ‖candidateRegularThirdVelocity y‖ ≤ (11 / 10 : ℝ) by
          rw [Real.norm_eq_abs]
          exact abs_candidateRegularThirdVelocity_le (hs (uIoc_subset_uIcc hy)))
  rw [candidateVelocityCurvature_sub_eq_integral hm hx,
    intervalIntegral.integral_add hr hj]
  exact (abs_add_le _ _).trans (add_le_add hb
    (abs_integral_candidateThirdBoundaryError_div_pi_le hm hx hxm))

private theorem intervalIntegrable_regular_moment {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) :
    IntervalIntegrable (fun y ↦ y ^ 2 * candidateRegularThirdVelocity y) volume 0 x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 5 :=
    uIcc_subset_Icc (by norm_num) hx
  exact ((continuous_id.pow 2).continuousOn.mul
    (continuousOn_candidateRegularThirdVelocity_left_half.mono hsub)).intervalIntegrable

/-- Integrating the regular third jet bounds its cancelling quadratic moment. -/
theorem abs_integral_candidateRegularThirdVelocity_moment_le {x : ℝ}
    (hx : 0 ≤ x) (hx5 : x ≤ 5) :
    |∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y| ≤ (11 / 30) * x ^ 3 := by
  calc
    _ ≤ ∫ y in (0 : ℝ)..x, |y ^ 2 * candidateRegularThirdVelocity y| :=
      intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ y in (0 : ℝ)..x, (11 / 10 : ℝ) * y ^ 2 := by
      apply intervalIntegral.integral_mono_on hx
        (intervalIntegrable_regular_moment ⟨hx, hx5⟩).abs
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
      intro y hy
      rw [abs_mul, abs_sq]
      simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, mul_comm] using mul_le_mul_of_nonneg_left
        (abs_candidateRegularThirdVelocity_le ⟨hy.1, hy.2.trans hx5⟩) (sq_nonneg y)
    _ = _ := by cas

/-- The second divided velocity derivative has an integrable origin majorant. -/
private theorem abs_deriv_two_dividedCandidateVelocity_le {x : ℝ} (hx : 0 < x) (hx5 : x ≤ 5) :
    |deriv (deriv dividedCandidateVelocity) x| ≤
      11 / 30 + 1 / (10 ^ 7 * Real.sqrt x) := by
  have he : IntervalIntegrable (fun y ↦ y ^ 2 * candidateThirdBoundaryError y) volume 0 x :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
      ((memLp_candidateThirdBoundaryError_origin ⟨hx.le, by linarith⟩).integrable
        (by norm_num))).continuousOn_mul (continuous_id.pow 2).continuousOn
  have hsplit : (∫ y in (0 : ℝ)..x, y ^ 2 *
      (candidateRegularThirdVelocity y + candidateThirdBoundaryError y / Real.pi)) =
        (∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y) +
          (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / Real.pi := by
    simp_rw [mul_add, ← mul_div_assoc]
    rw [intervalIntegral.integral_add (intervalIntegrable_regular_moment ⟨hx.le, hx5⟩)
      (he.div_const _), intervalIntegral.integral_div]
  have hreg : |(∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y) / x ^ 3| ≤
      11 / 30 := by
    rw [abs_div, abs_of_pos (pow_pos hx 3)]
    exact (div_le_iff₀ (pow_pos hx 3)).2
      (abs_integral_candidateRegularThirdVelocity_moment_le hx.le hx5)
  rw [(hasDerivAt_deriv_dividedCandidateVelocity
    ⟨by linarith, by linarith⟩ hx.ne').deriv,
    candidateDividedCurvatureNumerator_eq_integral ⟨hx.le, hx5⟩,
    hsplit, add_div, div_div]
  exact (abs_add_le _ _).trans (add_le_add hreg
    (abs_candidateThirdBoundaryError_moment_div_le hx (by linarith)))

/-- The integrable singular majorant gives a uniform half-cell divided-gradient modulus. -/
theorem abs_deriv_dividedCandidateVelocity_sub_le {x m : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 5) (hm : m ∈ Ioc (0 : ℝ) 5)
    (hxm : |x - m| ≤ 1 / 1600) :
    |deriv dividedCandidateVelocity x - deriv dividedCandidateVelocity m| ≤
      (11 / 30) * |x - m| + 1 / 10 ^ 8 := by
  have hd (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 5) :
      DifferentiableAt ℝ (deriv dividedCandidateVelocity) y :=
    (hasDerivAt_deriv_dividedCandidateVelocity
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.1.ne').differentiableAt
  have h := PDE.Analysis.norm_sub_le_of_deriv_le_add_inv_sqrt
    (f := deriv dividedCandidateVelocity) (A := (11 / 30 : ℝ)) (B := 1 / 10 ^ 7)
    (by norm_num)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y ⟨hy.1, hy.2.le⟩)
    (fun y hy ↦ show ‖deriv (deriv dividedCandidateVelocity) y‖ ≤
        11 / 30 + (1 / 10 ^ 7) / Real.sqrt y by
      rw [Real.norm_eq_abs, div_div]
      exact abs_deriv_two_dividedCandidateVelocity_le hy.1 hy.2.le) hx hm
  have hs : Real.sqrt |x - m| ≤ 1 / 40 := by
    nlinarith [Real.sq_sqrt (abs_nonneg (x - m)), Real.sqrt_nonneg |x - m|]
  rw [Real.norm_eq_abs] at h
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
