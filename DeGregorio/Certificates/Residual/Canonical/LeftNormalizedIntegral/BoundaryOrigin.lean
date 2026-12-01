/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.SourceOrigin
public import DeGregorio.Certificates.Residual.Convolution.ThirdBoundary

/-!
# The support boundary contribution near the origin

The support logarithm and rational term have quadratic displacement at zero.
The candidate curvature and outer slope bounds close this estimate.
The small interior second-jet logarithms are retained as a separate error.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Curvature

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The support boundary terms left after telescoping the interior second-jet jumps. -/
def candidateSupportThirdBoundary (x : ℝ) : ℝ :=
  -(profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.derivative.eval 10 *
      evenKnotLog x 10 +
    GlobalReplay.candidateSlopes (Fin.last 8000) * (1 / (x + 10) - 1 / (x - 10))

/-- Subtracting the explicit jump logarithms leaves exactly the support contribution. -/
private theorem velocityThirdBoundary_sub_error_eq (x : ℝ) :
    velocityThirdBoundary GlobalReplay.candidateSlopes x - candidateThirdBoundaryError x =
      candidateSupportThirdBoundary x := by
  rw [velocityThirdBoundary_eq]
  unfold candidateSupportThirdBoundary
  cas

private theorem evenKnotLog_sub_zero_eq (x y : ℝ) :
    evenKnotLog x y - evenKnotLog 0 y = evenLogOriginKernel x y := by
  have h (z : ℝ) : evenKnotLog z y = Real.log (y - z) + Real.log (y + z) := by
    unfold evenKnotLog
    rw [show z - y = -(y - z) by cas, show -z - y = -(y + z) by cas,
      Real.log_neg_eq_log, Real.log_neg_eq_log]
  rw [h x, h 0]
  unfold evenLogOriginKernel
  simp only [sub_zero, add_zero]
  cas

private theorem abs_support_rational_sub_zero_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(1 / (x + 10) - 1 / (x - 10)) -
      (1 / ((0 : ℝ) + 10) - 1 / ((0 : ℝ) - 10))| ≤ x ^ 2 / 495 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hd : 99 ≤ 100 - x ^ 2 := by linarith
  have hm : x - 10 ≠ 0 := by linarith [hx.2]
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hd0 : 100 - x ^ 2 ≠ 0 := by linarith
  have he : (1 / (x + 10) - 1 / (x - 10)) -
      (1 / ((0 : ℝ) + 10) - 1 / ((0 : ℝ) - 10)) =
        x ^ 2 / (5 * (100 - x ^ 2)) := by
    cas using hm hp hd0
  rw [he, abs_of_nonneg (div_nonneg (sq_nonneg x) (by linarith))]
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)

/-- The support terms vary by at most `x²/30` on the whole origin interval. -/
private theorem abs_candidateSupportThirdBoundary_sub_zero_le {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |candidateSupportThirdBoundary x - candidateSupportThirdBoundary 0| ≤ x ^ 2 / 30 := by
  have hc : |(profilePanel GlobalReplay.candidateSlopes
      (Fin.last 7999)).derivative.derivative.eval 10| ≤ 3 :=
    OriginTransfer.abs_candidate_second_le _ (by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot])
  have hs := abs_candidate_last_slope_le_one
  have hk : |evenKnotLog x 10 - evenKnotLog 0 10| ≤ x ^ 2 / 99 := by
    rw [evenKnotLog_sub_zero_eq]
    have h := abs_evenLogOriginKernel_le_div hx.1 (show x < 10 by linarith [hx.2])
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact h.trans (div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by nlinarith))
  have hr := abs_support_rational_sub_zero_le hx
  have he : candidateSupportThirdBoundary x - candidateSupportThirdBoundary 0 =
      -(profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.derivative.eval 10 *
          (evenKnotLog x 10 - evenKnotLog 0 10) +
        GlobalReplay.candidateSlopes (Fin.last 8000) *
          ((1 / (x + 10) - 1 / (x - 10)) -
            (1 / ((0 : ℝ) + 10) - 1 / ((0 : ℝ) - 10))) := by
    unfold candidateSupportThirdBoundary
    cas
  rw [he]
  have h := abs_add_le
    (-(profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.derivative.eval 10 *
      (evenKnotLog x 10 - evenKnotLog 0 10))
    (GlobalReplay.candidateSlopes (Fin.last 8000) *
      ((1 / (x + 10) - 1 / (x - 10)) -
        (1 / ((0 : ℝ) + 10) - 1 / ((0 : ℝ) - 10))))
  rw [abs_mul, abs_neg, abs_mul] at h
  have h₁ := mul_le_mul hc hk (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have h₂ := mul_le_mul hs hr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [sq_nonneg x]

/-- The regular part of the third velocity derivative; the jump error remains explicit. -/
def candidateRegularThirdVelocity (x : ℝ) : ℝ :=
  (velocityThirdSource GlobalReplay.candidateSlopes x + candidateSupportThirdBoundary x) /
    Real.pi

/-- The third derivative is the regular part plus all interior jump logarithms. -/
theorem hasDerivAt_candidate_velocityCurvature_split (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)))
      (candidateRegularThirdVelocity x + candidateThirdBoundaryError x / Real.pi) x := by
  have h := hasDerivAt_velocityCurvature GlobalReplay.candidateSlopes i hx
  have he := velocityThirdBoundary_sub_error_eq x
  convert h using 1
  unfold candidateRegularThirdVelocity
  rw [← he]
  cas

/-- The regular third velocity derivative of the candidate satisfies
`|v(x) - v(0)| ≤ (2/5) x` for `0 < x ≤ 1`. -/
theorem abs_candidateRegularThirdVelocity_sub_zero_le {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    |candidateRegularThirdVelocity x - candidateRegularThirdVelocity 0| ≤ (2 / 5) * x := by
  have hs := abs_velocityThirdSource_sub_zero_le_linear hx hx1
  have hb := abs_candidateSupportThirdBoundary_sub_zero_le ⟨hx.le, hx1⟩
  unfold candidateRegularThirdVelocity
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have h := abs_add_le
    (velocityThirdSource GlobalReplay.candidateSlopes x -
      velocityThirdSource GlobalReplay.candidateSlopes 0)
    (candidateSupportThirdBoundary x - candidateSupportThirdBoundary 0)
  rw [show ∀ a b c d : ℝ, (a - c) + (b - d) = (a + b) - (c + d) by intros; cas] at h
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  nlinarith [Real.pi_gt_three]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
