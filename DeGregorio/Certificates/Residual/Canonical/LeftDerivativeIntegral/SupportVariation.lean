/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.BoundaryOrigin
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Support

/-!
# Support third-velocity bounds through five

The support logarithms are separated from the left half. Their coefficients give a small uniform
modulus, without any endpoint approximation.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

private theorem abs_endpoint_second_le :
    |(profilePanel GlobalReplay.candidateSlopes
      (Fin.last 7999)).derivative.derivative.eval 10| ≤ 181 / 1000 := by
  simpa only [candidateEndpointSecondQ_cast] using abs_candidateEndpointSecondQ_le

private theorem support_eq (x : ℝ) :
    candidateSupportThirdBoundary x =
      -(profilePanel GlobalReplay.candidateSlopes
        (Fin.last 7999)).derivative.derivative.eval 10 *
          (Real.log (x - 10) + Real.log (x + 10)) +
        GlobalReplay.candidateSlopes (Fin.last 8000) * (1 / (x + 10) - 1 / (x - 10)) := by
  simp only [candidateSupportThirdBoundary, evenKnotLog_eq_log_sub, sub_neg_eq_add]

/-- Both support terms remain uniformly bounded on the complete left half. -/
theorem abs_candidateSupportThirdBoundary_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) :
    |candidateSupportThirdBoundary x| ≤ 6 / 5 := by
  have hm : |Real.log (x - 10)| ≤ 11 / 4 := by
    rw [show x - 10 = -(10 - x) by cas, Real.log_neg_eq_log]
    have h : 10 - x ∈ Icc (5 : ℝ) 15 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    generalize 10 - x = t at h ⊢
    cega
  have hp : |Real.log (x + 10)| ≤ 11 / 4 := by
    have h : x + 10 ∈ Icc (5 : ℝ) 15 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    generalize x + 10 = t at h ⊢
    cega
  have hr : |1 / (x + 10) - 1 / (x - 10)| ≤ 3 / 10 := by cega
  have hl : |Real.log (x - 10) + Real.log (x + 10)| ≤ 11 / 2 :=
    (abs_add_le _ _).trans (by linarith)
  have h₁ := mul_le_mul abs_endpoint_second_le hl (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul abs_candidate_endpoint_slope_le hr (abs_nonneg _) (by norm_num)
  rw [support_eq]
  have ht := abs_add_le
    (-(profilePanel GlobalReplay.candidateSlopes
      (Fin.last 7999)).derivative.derivative.eval 10 *
        (Real.log (x - 10) + Real.log (x + 10)))
    (GlobalReplay.candidateSlopes (Fin.last 8000) *
      (1 / (x + 10) - 1 / (x - 10)))
  rw [abs_mul, abs_neg, abs_mul] at ht
  linarith

/-- The support contribution is `1/10`-Lipschitz on `[0,5]`. -/
theorem abs_candidateSupportThirdBoundary_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) (hm : m ∈ Icc (0 : ℝ) 5) :
    |candidateSupportThirdBoundary x - candidateSupportThirdBoundary m| ≤
      (1 / 10) * |x - m| := by
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 5) :
      HasDerivAt candidateSupportThirdBoundary
        (-(profilePanel GlobalReplay.candidateSlopes
          (Fin.last 7999)).derivative.derivative.eval 10 *
            (1 / (z - 10) + 1 / (z + 10)) +
          GlobalReplay.candidateSlopes (Fin.last 8000) *
            (-(1 / (z + 10) ^ 2) + 1 / (z - 10) ^ 2)) z := by
    have hp : z + 10 ≠ 0 := by linarith [hz.1]
    have hn : z - 10 ≠ 0 := by linarith [hz.2]
    have hfun : candidateSupportThirdBoundary = fun t ↦
        -(profilePanel GlobalReplay.candidateSlopes
          (Fin.last 7999)).derivative.derivative.eval 10 *
            (Real.log (t - 10) + Real.log (t + 10)) +
          GlobalReplay.candidateSlopes (Fin.last 8000) *
            (1 / (t + 10) - 1 / (t - 10)) := funext support_eq
    rw [hfun]
    have hvalid := And.intro hp hn
    cas using hvalid
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 5) :
      ‖deriv candidateSupportThirdBoundary z‖ ≤ (1 / 10 : ℝ) := by
    have hlog : |1 / (z - 10) + 1 / (z + 10)| ≤ 3 / 10 := by cega
    have hrat : |-(1 / (z + 10) ^ 2) + 1 / (z - 10) ^ 2| ≤ 1 / 20 := by cega
    have h₁ := mul_le_mul abs_endpoint_second_le hlog (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul abs_candidate_endpoint_slope_le hrat (abs_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, (hd z hz).deriv]
    have ht := abs_add_le
      (-(profilePanel GlobalReplay.candidateSlopes
        (Fin.last 7999)).derivative.derivative.eval 10 * (1 / (z - 10) + 1 / (z + 10)))
      (GlobalReplay.candidateSlopes (Fin.last 8000) *
        (-(1 / (z + 10) ^ 2) + 1 / (z - 10) ^ 2))
    rw [abs_mul, abs_neg, abs_mul] at ht
    linarith
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hd z hz).differentiableAt) hb (convex_Icc (0 : ℝ) 5) hm hx

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
