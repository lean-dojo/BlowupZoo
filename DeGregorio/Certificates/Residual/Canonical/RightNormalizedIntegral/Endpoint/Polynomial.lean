/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Parameters
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Parameters

/-!
# Exact endpoint polynomial factors

The distance coordinate is `r = 10 - x`. Dividing the last cubic by its
endpoint zero gives a quadratic. Keeping this quotient exact preserves the
first-jet cancellation in the normalized residual.
-/

@[expose] public noncomputable section

open Set CAS.Splines CAS.Continuum DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

/-- The last candidate polynomial divided by `x - 10`, in the distance coordinate. -/
def quotientPolynomial (r : ℝ) : ℝ :=
  GlobalReplay.candidateSlopes (Fin.last 8000) -
    (candidateEndpointSecondQ : ℝ) * r / 2 + third * r ^ 2 / 6

/-- The spatial derivative of the last candidate polynomial at `10 - r`. -/
def derivativePolynomial (r : ℝ) : ℝ :=
  GlobalReplay.candidateSlopes (Fin.last 8000) -
    (candidateEndpointSecondQ : ℝ) * r + third * r ^ 2 / 2

private theorem endpoint_coefficients :
    candidatePanelCoefficients (Fin.last 7999) 10 =
      ![0, candidateSlopeQ (Fin.last 8000), candidateEndpointSecondQ / 2,
        candidateCenteredCoefficients 3 (Fin.last 7999) 0 / 6] := by
  cega [fast]

/-- The candidate's final panel has exactly the advertised endpoint factorization. -/
theorem profilePanel_last_eq (r : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).eval (10 - r) =
      -r * quotientPolynomial r := by
  have h := candidatePanelCoefficients_sound 0 (Fin.last 7999) 10 (10 - r)
  simp only [Function.iterate_zero_apply, endpoint_coefficients, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, Fin.val_two, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat,
    pow_zero, pow_one, zero_mul, zero_add, candidateSlopeQ_cast] at h
  rw [h]
  unfold quotientPolynomial third
  cas

/-- Differentiating the candidate cubic gives the second quadratic factor. -/
theorem derivative_profilePanel_last_eq (r : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.eval (10 - r) =
      derivativePolynomial r := by
  have h := candidatePanelCoefficients_sound 1 (Fin.last 7999) 10 (10 - r)
  simp only [Function.iterate_one, endpoint_coefficients, differentiateCubicCoefficients,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Rat.cast_zero, Rat.cast_div,
    Rat.cast_mul, Rat.cast_ofNat, pow_zero, pow_one, zero_mul, add_zero, mul_one,
    candidateSlopeQ_cast] at h
  rw [h]
  unfold derivativePolynomial third
  cas

private theorem sub_mem_last_panel {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    10 - r ∈ Icc (referenceMesh.panelLeft (Fin.last 7999))
      (referenceMesh.panelRight (Fin.last 7999)) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  norm_num [panelLeftQ, panelRightQ]
  constructor <;> linarith [hr.1, hr.2]

/-- The divided polynomial is bounded throughout the last closed panel. -/
theorem abs_quotientPolynomial_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    |quotientPolynomial r| ≤ 501 / 500 := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · subst r
    simp only [quotientPolynomial, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, sub_zero, add_zero]
    rw [abs_of_nonneg (by linarith [slope_mem.1])]
    linarith [slope_mem.2]
  · have h := abs_candidate_jet_le_endpoint (Fin.last 7999) (sub_mem_last_panel hr)
    rw [profilePanel_last_eq, abs_mul, abs_neg, abs_of_pos hpos] at h
    nlinarith only [h, hpos]

/-- The derivative polynomial has the same uniform bound. -/
theorem abs_derivativePolynomial_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    |derivativePolynomial r| ≤ 501 / 500 := by
  rw [← derivative_profilePanel_last_eq]
  exact abs_candidate_first_jet_le _ (sub_mem_last_panel hr)

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
