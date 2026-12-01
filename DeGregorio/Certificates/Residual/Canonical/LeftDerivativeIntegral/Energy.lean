/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.PanelEnergy
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table

/-!
# The complete left normalized derivative energy

The checked regular midpoint sum is `1/7500`. The variation and jump
energies account for the continuum between midpoints, including the origin.
Their sum is strictly within the derivative budget needed for IF4.
-/

@[expose] public noncomputable section

open MeasureTheory Set DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

/-- Continuum control for `(F'/x)'` on all 4000 left panels. -/
theorem sum_integral_normalized_derivative_sq_le :
    (∑ i : Fin 4000, ∫ x in referenceMesh.panelLeft (i.castAdd 4000)..
      referenceMesh.panelRight (i.castAdd 4000),
      deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2) ≤
        1 / 4000 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_deriv_normalized_residual_derivative_sq_le i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [sum_integral_reference_left_panels_of_intervalIntegrable
    intervalIntegrable_candidateThirdBoundaryError_sq_left] at h
  have hm := SecondDerivativeSquares.normalized_midpoint_square_sum_le
  change (1 / 800 : ℝ) *
    (∑ i : Fin 4000, normalizedRegularResidualSecond (i.castAdd 4000)
      (referenceMidpointQ (i.castAdd 4000)) ^ 2) ≤ 1 / 7500 at hm
  have hj := integral_candidateThirdBoundaryError_sq_left_le
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
