/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.JumpPrimitive
public import DeGregorio.Certificates.Residual.Convolution.GlobalRemainder
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# An integrable derivative majorant on the first origin cell

The regular velocity jet contributes a small constant to the divided residual
derivative. The rounded-slope logarithms contribute at most
`10⁻⁷ / sqrt x`, by their weighted primitive estimate. This majorant is
integrable up to zero and retains the first cubic's exact quadratic coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Curvature

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

private theorem intervalIntegrable_regular_moment {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ y ^ 2 * candidateRegularThirdVelocity y) volume 0 x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  exact ((continuous_id.pow 2).continuousOn.mul
    (continuousOn_candidateRegularThirdVelocity.mono hsub)).intervalIntegrable

/-- The small origin jet controls its weighted primitive throughout `[0,1]`. -/
theorem abs_integral_candidateRegularThirdVelocity_moment_le {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    |∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y| ≤
      (17 / 150) * x ^ 3 + x ^ 4 / 10 := by
  calc
    _ ≤ ∫ y in (0 : ℝ)..x, |y ^ 2 * candidateRegularThirdVelocity y| :=
      intervalIntegral.abs_integral_le_integral_abs hx.le
    _ ≤ ∫ y in (0 : ℝ)..x, y ^ 2 * (17 / 50 + (2 / 5) * y) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le
        (intervalIntegrable_regular_moment ⟨hx.le, hx1⟩).abs
        (((continuous_id.pow 2).mul (continuous_const.add
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      intro y hy
      rw [abs_mul, abs_sq]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
      change |candidateRegularThirdVelocity y| ≤ 17 / 50 + (2 / 5) * y
      have h := abs_add_le
        (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)
        (candidateRegularThirdVelocity 0)
      rw [sub_add_cancel] at h
      linarith [abs_candidateRegularThirdVelocity_zero_le,
        abs_candidateRegularThirdVelocity_sub_zero_le hy.1 (hy.2.le.trans hx1)]
    _ = _ := by cas

/-- The second divided velocity derivative keeps only an integrable origin singularity. -/
theorem abs_deriv_two_dividedCandidateVelocity_origin_le {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    |deriv (deriv dividedCandidateVelocity) x| ≤
      17 / 150 + x / 10 + 1 / (10 ^ 7 * Real.sqrt x) := by
  have he : IntervalIntegrable (fun y ↦ y ^ 2 * candidateThirdBoundaryError y) volume 0 x :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
      ((memLp_candidateThirdBoundaryError_origin ⟨hx.le, by linarith⟩).integrable
        (by norm_num))).continuousOn_mul (continuous_id.pow 2).continuousOn
  have hsplit : (∫ y in (0 : ℝ)..x, y ^ 2 *
      (candidateRegularThirdVelocity y + candidateThirdBoundaryError y / Real.pi)) =
        (∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y) +
          (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / Real.pi := by
    simp_rw [mul_add, ← mul_div_assoc]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_regular_moment ⟨hx.le, hx1⟩) (he.div_const _),
      intervalIntegral.integral_div]
  have hreg : |(∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity y) / x ^ 3| ≤
      17 / 150 + x / 10 := by
    rw [abs_div, abs_of_pos (pow_pos hx 3)]
    apply (div_le_iff₀ (pow_pos hx 3)).2
    have h := abs_integral_candidateRegularThirdVelocity_moment_le hx hx1
    convert h using 1
    cas
  rw [(hasDerivAt_deriv_dividedCandidateVelocity
    ⟨by linarith, by linarith⟩ hx.ne').deriv,
    candidateDividedCurvatureNumerator_eq_integral ⟨hx.le, hx1⟩, hsplit, add_div,
    div_div]
  exact (abs_add_le _ _).trans (add_le_add hreg
    (abs_candidateThirdBoundaryError_moment_div_le hx (by linarith)))

/-- The first cell has a small derivative majorant, with no regularity premise at zero. -/
theorem abs_deriv_candidateLeftNormalizedResidual_first_cell_le {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) :
    |deriv candidateLeftNormalizedResidual x| ≤
      1 / 6 + 1 / (10 ^ 7 * Real.sqrt x) := by
  have hp : x ∈ Ioo (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot] using hx
  have hu := candidateCurvature_mem_cell 0 (by decide) hp
  have huabs : |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x| ≤
      5 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hr := abs_candidate_reaction_le 0 (RemainderBounds.remainder_checked 0)
    ⟨hp.1.le, hp.2.le⟩
  have hv := abs_deriv_two_dividedCandidateVelocity_origin_le hx.1 (by linarith [hx.2])
  have ha : |(-4503591359261759 / 4503599627370496 : ℝ) +
      (125 / 4503599627370496) * x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2]
  have hd : |(532655330625 / 70368744177664 : ℝ)| ≤ 1 / 125 := by norm_num
  have hnum : (x ^ 2 * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      2 * x * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x +
      2 * interpolatedVelocity GlobalReplay.candidateSlopes x) / x ^ 3 =
        deriv (deriv dividedCandidateVelocity) x :=
    (hasDerivAt_deriv_dividedCandidateVelocity
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1.ne').deriv.symm
  have hb : |x * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
      2 * (candidateNormalization +
        deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x)| ≤
          x * (5 / 2) + 6 := by
    have h := abs_sub
      (x * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x)
      (2 * (candidateNormalization +
        deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x))
    rw [abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    nlinarith [mul_le_mul_of_nonneg_left huabs hx.1.le]
  rw [(hasDerivAt_normalized_firstPanel hx).deriv, hnum]
  have h₁ := mul_le_mul ha hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ := mul_le_mul hd hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 125)
  calc
    _ ≤ |(-4503591359261759 / 4503599627370496 : ℝ) +
          (125 / 4503599627370496) * x| *
        |deriv (deriv dividedCandidateVelocity) x| +
          |(532655330625 / 70368744177664 : ℝ)| *
            |x * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
              2 * (candidateNormalization +
                deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x)| := by
      simpa only [abs_mul] using abs_add_le
        (((-4503591359261759 / 4503599627370496 : ℝ) +
          (125 / 4503599627370496) * x) * deriv (deriv dividedCandidateVelocity) x)
        ((532655330625 / 70368744177664 : ℝ) *
          (x * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
            2 * (candidateNormalization +
              deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x)))
    _ ≤ _ := by linarith [hx.2]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
