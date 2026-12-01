/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Integration.DerivativeEnergy
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Domain
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Identity
public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Table
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Integral
public import DeGregorio.Certificates.ScalarClosure

/-!
# Left weighted derivative quadrature

The checked midpoint values control the normalized derivative `F_c' / x`.
Its derivative energy bounds what happens between those midpoints, including
the panel next to the origin. Summing the panels leaves enough room to transfer
the candidate bound to the canonical residual.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

/-- The left half of the checked table is the midpoint sum of `F_c' / x`. -/
private theorem normalized_derivative_midpoint_square_sum_le :
    (1 / 800 : ℝ) * (∑ i : Fin 4000,
      (deriv (candidatePanelResidual (i.castAdd 4000))
        (referenceMidpointQ (i.castAdd 4000)) / (referenceMidpointQ (i.castAdd 4000) : ℝ)) ^ 2) ≤
      22 / 10 ^ 10 := by
  have h := DerivativeSquares.left_midpoint_square_sum_le
  rw [Fin.sum_univ_add (a := 4000) (b := 4000)] at h
  have hleft (i : Fin 4000) :
      (leftDerivativeMidpointWeight (i.castAdd 4000).val : ℝ) *
          deriv (candidatePanelResidual (i.castAdd 4000))
            (referenceMidpointQ (i.castAdd 4000)) ^ 2 =
        (deriv (candidatePanelResidual (i.castAdd 4000))
          (referenceMidpointQ (i.castAdd 4000)) /
            (referenceMidpointQ (i.castAdd 4000) : ℝ)) ^ 2 := by
    simp only [leftDerivativeMidpointWeight, Fin.val_castAdd, i.isLt, ↓reduceIte,
      referenceMidpointQ, Rat.cast_pow, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
    have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    cas using (show (2 : ℝ) * i.val + 1 ≠ 0 by positivity)
  have hright (i : Fin 4000) :
      (leftDerivativeMidpointWeight (Fin.natAdd 4000 i).val : ℝ) *
        deriv (candidatePanelResidual (Fin.natAdd 4000 i))
          (referenceMidpointQ (Fin.natAdd 4000 i)) ^ 2 = 0 := by
    simp [leftDerivativeMidpointWeight]
  simpa only [hleft, hright, Finset.sum_const_zero, add_zero] using h

/-- On each left panel, derivative energy controls displacement from the midpoint. -/
theorem integral_normalized_derivative_sq_le (i : Fin 4000)
    (he : MemLp (deriv (fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x)) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000))))) :
    (∫ x in referenceMesh.panelLeft (i.castAdd 4000)..referenceMesh.panelRight (i.castAdd 4000),
      (deriv (candidatePanelResidual (i.castAdd 4000)) x / x) ^ 2) ≤
      (7 / 6) * (1 / 800) *
        (deriv (candidatePanelResidual (i.castAdd 4000))
          (referenceMidpointQ (i.castAdd 4000)) /
            (referenceMidpointQ (i.castAdd 4000) : ℝ)) ^ 2 +
      (7 * (1 / 800) ^ 2 / 8) *
        (∫ x in referenceMesh.panelLeft (i.castAdd 4000)..referenceMesh.panelRight (i.castAdd 4000),
          deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2) := by
  have h := integral_sq_le_midpoint_affine_deriv_energy
    (g := fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x)
    (r := 0) (η := 1 / 6) (referenceMesh.panelLeft_lt_panelRight (i.castAdd 4000))
    (by norm_num)
    (fun x hx ↦ (hasDerivAt_normalized_residual_derivative (i.castAdd 4000) hx).differentiableAt)
    (memLp_normalized_residual_derivative i) he
  rw [← referenceMidpointQ_eq_panel_midpoint, referenceMesh_panel_width] at h
  norm_num at h ⊢
  linarith

/-- Summing the midpoint estimate bounds the candidate IF4 integral `∫₀⁵ F_c'²/x²` by
`293/10¹¹`, given the derivative energy of the 4000 left panels. -/
theorem integral_candidate_leftWeighted_sq_le_of_derivative_energy
    (he : ∀ i : Fin 4000,
      MemLp (deriv (fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x)) 2
        (volume.restrict (Ioc (referenceMesh.panelLeft (i.castAdd 4000))
          (referenceMesh.panelRight (i.castAdd 4000)))))
    (hbudget : (∑ i : Fin 4000,
      ∫ x in referenceMesh.panelLeft (i.castAdd 4000)..referenceMesh.panelRight (i.castAdd 4000),
        deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2) ≤
      1 / 4000) :
    (∫ x in (0 : ℝ)..5, candidateResidualDeriv x ^ 2 / x ^ 2) ≤ 293 / 10 ^ 11 := by
  rw [integral_candidateResidualDeriv_leftWeighted_sq_eq_sum]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_normalized_derivative_sq_le i (he i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hmid := normalized_derivative_midpoint_square_sum_le
  linarith

/-- The candidate budget and the independently proved transfer error give `IF4 ≤ 3 · 10⁻⁹`. -/
theorem integral_canonical_leftWeighted_sq_le_of_derivative_energy
    (he : ∀ i : Fin 4000,
      MemLp (deriv (fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x)) 2
        (volume.restrict (Ioc (referenceMesh.panelLeft (i.castAdd 4000))
          (referenceMesh.panelRight (i.castAdd 4000)))))
    (hbudget : (∑ i : Fin 4000,
      ∫ x in referenceMesh.panelLeft (i.castAdd 4000)..referenceMesh.panelRight (i.castAdd 4000),
        deriv (fun y ↦ deriv (candidatePanelResidual (i.castAdd 4000)) y / y) x ^ 2) ≤
      1 / 4000) :
    (∫ x in (0 : ℝ)..5, canonicalResidualDeriv x ^ 2 / x ^ 2) ≤ leftDerivativeIntegralUpper := by
  have h := integral_canonicalResidualDeriv_leftWeighted_sq_le_of_candidate
    (η := 1 / 1000) (by norm_num)
    (integral_candidate_leftWeighted_sq_le_of_derivative_energy he hbudget)
  norm_num [leftDerivativeIntegralUpper] at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
