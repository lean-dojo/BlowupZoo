/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.RegularVariation
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Domain

/-!
# Derivative energy of the origin-weighted residual

The midpoint value and the proved regular variation bound control the regular
part. The complete knot-logarithm error has its existing L² domain. This gives
both the derivative domain and a quantitative panel energy, including the
first panel, without endpoint differentiability assumptions.
-/

@[expose] public noncomputable section

open MeasureTheory Set DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- A square majorant for the derivative includes every interior jump logarithm. -/
private theorem normalized_derivative_sq_le_majorant (i : Fin 4000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) :
    deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2 ≤
      (1001 / 800) *
        normalizedRegularResidualSecond (i.castAdd 4000)
          (referenceMidpointQ (i.castAdd 4000)) ^ 2 +
        1001 / (200 * 560 ^ 2) + 1100 * candidateThirdBoundaryError x ^ 2 := by
  let k := i.castAdd 4000
  let r := normalizedRegularResidualSecond k x
  let m := normalizedRegularResidualSecond k (referenceMidpointQ k)
  let j := candidateThirdBoundaryError x / Real.pi * dividedCandidatePanel k x
  have hv := abs_normalizedRegularResidualSecond_sub_midpoint_le i hx
  have hv2 : (r - m) ^ 2 ≤ (1 / 560 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hv
  have hy := two_mul_le_add_mul_sq (a := m) (b := r - m)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hr : r ^ 2 ≤ (5 / 4) * m ^ 2 + 5 / 560 ^ 2 := by
    norm_num at hy
    nlinarith only [hv2, hy]
  have hx0 : 0 < x := lt_of_le_of_lt (by
    change (0 : ℝ) ≤ (k.val : ℝ) / 800
    positivity) hx.1
  have hq := abs_dividedCandidatePanel_le k ⟨hx.1.le, hx.2.le⟩ hx0
  have hj : |j| ≤ (501 / 500) * |candidateThirdBoundaryError x| := by
    have hp : |dividedCandidatePanel k x| / Real.pi ≤ 501 / 500 := by
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.pi_gt_three]
    dsimp only [j]
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
    have h := mul_le_mul_of_nonneg_left hp (abs_nonneg (candidateThirdBoundaryError x))
    calc
      _ = |candidateThirdBoundaryError x| * (|dividedCandidatePanel k x| / Real.pi) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hj2 : j ^ 2 ≤ (501 / 500 : ℝ) ^ 2 * candidateThirdBoundaryError x ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hj
  have hyj := two_mul_le_add_mul_sq (a := r) (b := j)
    (by norm_num : (0 : ℝ) < 1 / 1000)
  norm_num at hyj
  rw [(hasDerivAt_normalized_residual_derivative k hx).deriv]
  change (r + j) ^ 2 ≤ (1001 / 800) * m ^ 2 +
    1001 / (200 * 560 ^ 2) + 1100 * candidateThirdBoundaryError x ^ 2
  nlinarith only [hr, hj2, hyj, sq_nonneg (candidateThirdBoundaryError x)]

/-- The normalized derivative belongs to L², including the origin panel. -/
theorem memLp_deriv_normalized_residual_derivative (i : Fin 4000) :
    MemLp (deriv (fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x)) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)))) := by
  apply (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).2
  have hmajor := (integrable_const
    ((1001 / 800 : ℝ) *
      normalizedRegularResidualSecond (i.castAdd 4000)
        (referenceMidpointQ (i.castAdd 4000)) ^ 2 + 1001 / (200 * 560 ^ 2))).add
      ((memLp_candidateThirdBoundaryError_panel (i.castAdd 4000)).integrable_sq.const_mul 1100)
  apply hmajor.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs, abs_sq, Pi.add_apply] using
    normalized_derivative_sq_le_majorant i hx

/-- Integrating the panel derivative preserves the small checked midpoint square. -/
theorem integral_deriv_normalized_residual_derivative_sq_le (i : Fin 4000) :
    (∫ x in referenceMesh.panelLeft (i.castAdd 4000)..referenceMesh.panelRight (i.castAdd 4000),
      deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2) ≤
      (1 / 800) * ((1001 / 800) *
        normalizedRegularResidualSecond (i.castAdd 4000)
          (referenceMidpointQ (i.castAdd 4000)) ^ 2 + 1001 / (200 * 560 ^ 2)) +
        1100 * (∫ x in referenceMesh.panelLeft (i.castAdd 4000)..
          referenceMesh.panelRight (i.castAdd 4000), candidateThirdBoundaryError x ^ 2) := by
  have hab := (referenceMesh.panelLeft_lt_panelRight (i.castAdd 4000)).le
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (memLp_deriv_normalized_residual_derivative i).integrable_sq
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (memLp_candidateThirdBoundaryError_panel (i.castAdd 4000)).integrable_sq
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (1001 / 800 : ℝ) *
      normalizedRegularResidualSecond (i.castAdd 4000)
        (referenceMidpointQ (i.castAdd 4000)) ^ 2 + 1001 / (200 * 560 ^ 2)) volume
      (referenceMesh.panelLeft (i.castAdd 4000)) (referenceMesh.panelRight (i.castAdd 4000)) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hd (hc.add (hj.const_mul 1100))
    (fun x hx ↦ normalized_derivative_sq_le_majorant i hx)
  rw [intervalIntegral.integral_add hc (hj.const_mul 1100),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, referenceMesh_panel_width] at h
  exact h

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
