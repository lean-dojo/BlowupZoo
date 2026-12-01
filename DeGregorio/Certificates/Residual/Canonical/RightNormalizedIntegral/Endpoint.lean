/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Comparison
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# The IF2 last-panel integral

The candidate's normalized residual square integrates to at most
`1.6 · 10⁻¹⁰` on `[7999/800,10]`. All endpoint parameters, polynomial
coefficients, and velocity remainders come from the rounded candidate.
The continuous divided-difference normalization includes the endpoint itself.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace DeGregorio.Certificates.Residual

open RightNormalizedIntegral.Endpoint

private theorem integral_endpoint_error_sq :
    (∫ r in (0 : ℝ)..(1 / 800), ((19539 / 5000000) * r) ^ 2) =
      127257507 / 12800000000000000000000 := by
  cas

/-- On the final panel `[7999/800, 10]` the rounded candidate's normalized residual
has square integral at most `1.6 × 10⁻¹⁰`. -/
theorem integral_candidateRightNormalizedResidual_sq_last_le :
    (∫ x in (7999 / 800 : ℝ)..10, candidateRightNormalizedResidual x ^ 2) ≤
      2 / 12500000000 := by
  have hchange := intervalIntegral.integral_comp_sub_left
    (f := fun x ↦ candidateRightNormalizedResidual x ^ 2)
    (a := (0 : ℝ)) (b := 1 / 800) 10
  norm_num only at hchange
  rw [← hchange]
  have hu : IntervalIntegrable (fun r ↦ envelope r ^ 2) volume (0 : ℝ) (1 / 800) :=
    (continuous_envelope.pow 2).intervalIntegrable _ _
  have he : IntervalIntegrable (fun r : ℝ ↦ ((19539 / 5000000) * r) ^ 2)
      volume (0 : ℝ) (1 / 800) :=
    ((continuous_const.mul continuous_id).pow 2).intervalIntegrable _ _
  calc
    _ ≤ ∫ r in (0 : ℝ)..(1 / 800),
        (101 / 100) * envelope r ^ 2 + 101 * ((19539 / 5000000) * r) ^ 2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        (((continuous_candidateRightNormalizedResidual.comp
          (continuous_const.sub continuous_id)).pow 2).intervalIntegrable _ _)
        ((hu.const_mul _).add (he.const_mul _))
      exact fun r hr ↦ candidateRightNormalizedResidual_sq_le hr
    _ = (101 / 100) * (∫ r in (0 : ℝ)..(1 / 800), envelope r ^ 2) +
        101 * (127257507 / 12800000000000000000000) := by
      rw [intervalIntegral.integral_add (hu.const_mul _) (he.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_endpoint_error_sq]
    _ ≤ (101 / 100) * (39 / 250000000000) +
        101 * (127257507 / 12800000000000000000000) := by
      gcongr
      exact integral_envelope_sq_le
    _ ≤ 2 / 12500000000 := by norm_num

end DeGregorio.Certificates.Residual
