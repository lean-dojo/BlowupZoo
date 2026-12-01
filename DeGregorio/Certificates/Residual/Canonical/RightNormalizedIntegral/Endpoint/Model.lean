/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Coefficients
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Polynomial
public import PDE.Analysis.Calculus.Deriv.LogEndpointRemainder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Signed endpoint residual model and its integral

The model retains the cancellation between the transport and reaction jets.
Its logarithmic coefficient is positive; the full model is negative on the
last panel. A single continuous `r log r` envelope therefore suffices, and its
square has an explicit continuous primitive at zero.
-/

@[expose] public noncomputable section

open Set MeasureTheory PDE.Analysis DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

/-- The regular coefficient after cancellation of the endpoint first jets. -/
def modelConstantCoefficient (r : ℝ) : ℝ :=
  reaction * (candidateEndpointSecondQ : ℝ) / 2 -
    GlobalReplay.candidateSlopes (Fin.last 8000) * curvatureConstant / 2 -
    GlobalReplay.candidateSlopes (Fin.last 8000) * logCoefficient / 4 +
    (-reaction * third / 3 - (candidateEndpointSecondQ : ℝ) * logCoefficient / 4) * r +
    (third * curvatureConstant / 12 + 5 * third * logCoefficient / 24) * r ^ 2

/-- The positive logarithmic coefficient of the normalized residual model. -/
def modelLogCoefficient (r : ℝ) : ℝ :=
  GlobalReplay.candidateSlopes (Fin.last 8000) * logCoefficient / 2 -
    third * logCoefficient / 12 * r ^ 2

/-- The signed normalized residual of the logarithmic endpoint velocity model. -/
def residualModel (r : ℝ) : ℝ :=
  r * modelConstantCoefficient r + modelLogCoefficient r * (r * Real.log r)

private theorem logarithmic_model_identity (A K a s q t r : ℝ) (hr : r ≠ 0) :
    r * (A * q / 2 - s * K / 2 - s * a / 4 +
        (-A * t / 3 - q * a / 4) * r + (t * K / 12 + 5 * t * a / 24) * r ^ 2) +
      (s * a / 2 - t * a / 12 * r ^ 2) * (r * Real.log r) =
      rightLogSlope 10 A K a (10 - r) * (s - q * r / 2 + t * r ^ 2 / 6) +
        rightLogPrimitive 10 A K a (10 - r) / r * (s - q * r + t * r ^ 2 / 2) := by
  unfold rightLogSlope rightLogPrimitive
  cas using hr

/-- An exact identity connects the factored model to the two velocity primitives. -/
theorem residualModel_eq {r : ℝ} (hr : r ≠ 0) :
    residualModel r =
      rightLogSlope 10 reaction curvatureConstant logCoefficient (10 - r) *
        quotientPolynomial r +
      rightLogPrimitive 10 reaction curvatureConstant logCoefficient (10 - r) / r *
        derivativePolynomial r :=
  logarithmic_model_identity reaction curvatureConstant logCoefficient
    (GlobalReplay.candidateSlopes (Fin.last 8000)) candidateEndpointSecondQ third r hr

/-- The regular model coefficient remains positive, including the whole panel width. -/
private theorem modelConstantCoefficient_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    modelConstantCoefficient r ∈ Icc (3 / 1000 : ℝ) (1 / 10) :=
  (endpoint_model_coefficients_mem reaction_mem curvatureConstant_mem logCoefficient_mem
    slope_mem second_mem third_mem hr).1

/-- The logarithmic coefficient has a positive, narrow enclosure on the last panel. -/
private theorem modelLogCoefficient_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    modelLogCoefficient r ∈ Icc (7 / 100 : ℝ) (7008 / 100000) :=
  (endpoint_model_coefficients_mem reaction_mem curvatureConstant_mem logCoefficient_mem
    slope_mem second_mem third_mem hr).2

/-- A continuous majorant that preserves the sign of the logarithmic residual model. -/
def envelope (r : ℝ) : ℝ :=
  -(3 / 1000) * r - (7008 / 100000) * (r * Real.log r)

/-- The majorant extends continuously through the support endpoint. -/
theorem continuous_envelope : Continuous envelope :=
  (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)

private theorem log_width_mem :
    Real.log (1 / 800 : ℝ) ∈ Icc (-66847 / 10000 : ℝ) (-66845 / 10000) := by
  have h (r : ℝ) (hr : r ∈ Icc (1 / 800 : ℝ) (1 / 800)) :
      Real.log r ∈ Icc (-66847 / 10000 : ℝ) (-66845 / 10000) := by cega
  exact h _ ⟨le_rfl, le_rfl⟩

/-- The sign information bounds the model by the single logarithmic envelope. -/
theorem abs_residualModel_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 800)) :
    |residualModel r| ≤ envelope r := by
  have hp := modelConstantCoefficient_mem (Ioo_subset_Icc_self hr)
  have hq := modelLogCoefficient_mem (Ioo_subset_Icc_self hr)
  have hl : Real.log r ≤ -6 := by
    have h := Real.log_le_log hr.1 hr.2.le
    linarith [log_width_mem.2]
  have hneg : modelConstantCoefficient r + modelLogCoefficient r * Real.log r ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hl (by linarith [hq.1] :
      0 ≤ modelLogCoefficient r)
    linarith [hp.2, hq.1]
  have hmodel : residualModel r =
      r * (modelConstantCoefficient r + modelLogCoefficient r * Real.log r) := by
    unfold residualModel
    cas
  rw [hmodel, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.1.le hneg)]
  have hlog := mul_le_mul_of_nonpos_right hq.2 (by linarith : Real.log r ≤ 0)
  have h := mul_le_mul_of_nonneg_left (add_le_add hp.1 hlog) hr.1.le
  unfold envelope
  nlinarith only [h]

private def envelopePrimitive (r : ℝ) : ℝ :=
  r * envelope r ^ 2 / 3 +
    (2 * (7008 / 100000) / 9) * r ^ 2 * envelope r +
    (2 * (7008 / 100000) ^ 2 / 27) * r ^ 3

private theorem continuous_envelopePrimitive : Continuous envelopePrimitive := by
  unfold envelopePrimitive
  exact (((continuous_id.mul (continuous_envelope.pow 2)).div_const 3).add
    ((continuous_const.mul (continuous_id.pow 2)).mul continuous_envelope)).add
      (continuous_const.mul (continuous_id.pow 3))

private theorem hasDerivAt_envelopePrimitive {r : ℝ} (hr : 0 < r) :
    HasDerivAt envelopePrimitive (envelope r ^ 2) r := by
  unfold envelopePrimitive envelope
  cas using hr

private theorem envelopePrimitive_width_le :
    envelopePrimitive (1 / 800) ≤ 39 / 250000000000 := by
  have h (z : ℝ) (hz : z ∈ Icc (-66847 / 10000 : ℝ) (-66845 / 10000)) :
      (1 / 800) * (-(3 / 1000) * (1 / 800) - (7008 / 100000) * ((1 / 800) * z)) ^ 2 / 3 +
        (2 * (7008 / 100000) / 9) * (1 / 800) ^ 2 *
          (-(3 / 1000) * (1 / 800) - (7008 / 100000) * ((1 / 800) * z)) +
        (2 * (7008 / 100000) ^ 2 / 27) * (1 / 800) ^ 3 ≤
          (39 / 250000000000 : ℝ) := by cega
  exact h _ log_width_mem

/-- The squared logarithmic envelope uses at most `1.56 · 10⁻¹⁰` of the endpoint budget. -/
theorem integral_envelope_sq_le :
    (∫ r in (0 : ℝ)..(1 / 800), envelope r ^ 2) ≤ 39 / 250000000000 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    continuous_envelopePrimitive.continuousOn
    (fun r hr ↦ hasDerivAt_envelopePrimitive hr.1)
    ((continuous_envelope.pow 2).intervalIntegrable _ _)]
  simpa only [envelopePrimitive, envelope, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), neg_zero, sub_self, zero_div, add_zero, sub_zero] using
    envelopePrimitive_width_le

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
