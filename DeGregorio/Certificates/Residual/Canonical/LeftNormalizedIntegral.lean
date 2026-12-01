/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.FirstCell
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.InteriorQuadrature
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.MidpointSlopes
public import DeGregorio.Certificates.ScalarClosure

/-!
# The canonical left-normalized residual integral

The candidate integral is at most `7.999 × 10⁻¹⁰`. On the first cell, an
integrable derivative majorant preserves the origin cancellations and includes
the rounded-slope logarithms. The next 799 cells use affine midpoint models:
the value and slope sums are checked, and the summed L² curvature
remainder is at most ten. The tail from one to five uses the existing midpoint
table and the residual derivative bound.

The quantitative exact-slope transfer then gives the canonical IF1 bound
`8 × 10⁻¹⁰`. All numerical and regularity inputs are discharged for the fixed
profile.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace DeGregorio.Certificates.Residual

open Convolution.LeftNormalizedIntegral

/-- Only the candidate origin integral remains after certifying the continuum tail. -/
private theorem integral_candidateLeftNormalizedResidual_sq_le_origin :
    (∫ x in (0 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2) ≤
      (∫ x in (0 : ℝ)..1, candidateLeftNormalizedResidual x ^ 2) + 1 / 10 ^ 11 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_normalized_sq (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 5)
      (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 5))
    (intervalIntegrable_normalized_sq (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 5)
      (by norm_num : (5 : ℝ) ∈ Icc (0 : ℝ) 5))
  rw [← hsplit]
  exact add_le_add le_rfl integral_normalized_sq_one_five_le

/-- The certified first cell and tail leave only the 799 interior cells before one. -/
private theorem integral_candidateLeftNormalizedResidual_sq_le_interior :
    (∫ x in (0 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2) ≤
      (∫ x in (1 / 800 : ℝ)..1, candidateLeftNormalizedResidual x ^ 2) +
        22 / 10 ^ 12 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_normalized_sq (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 5)
      (by norm_num : (1 / 800 : ℝ) ∈ Icc (0 : ℝ) 5))
    (intervalIntegrable_normalized_sq (by norm_num : (1 / 800 : ℝ) ∈ Icc (0 : ℝ) 5)
      (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 5))
  have h := integral_candidateLeftNormalizedResidual_sq_le_origin
  rw [← hsplit] at h
  linarith [integral_candidateLeftNormalizedResidual_sq_first_cell_le]

/-- The midpoint slope sum closes the 799-cell continuum estimate. -/
private theorem integral_candidateLeftNormalizedResidual_sq_interior_le :
    (∫ x in (1 / 800 : ℝ)..1, candidateLeftNormalizedResidual x ^ 2) ≤
      7779 / 10 ^ 13 := by
  have hi := integral_candidateLeftNormalizedResidual_sq_interior_le_midpointSlopes
  have hs := midpoint_slope_sq_sum_le
  rw [Fin.sum_univ_succ] at hs
  dsimp only [interiorPanel] at hi
  norm_num at hi hs ⊢
  have hn := sq_nonneg
    (deriv candidateLeftNormalizedResidual (referenceMidpointQ (0 : Fin 8000)))
  linarith only [hi, hs, hn]

/-- The candidate IF1 integral `∫₀⁵ (F_c/x²)²` is at most `7999/10¹³`: the origin cell, the
interior cells and the tail. -/
theorem integral_candidateLeftNormalizedResidual_sq_le :
    (∫ x in (0 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2) ≤
      7999 / 10 ^ 13 := by
  linarith [integral_candidateLeftNormalizedResidual_sq_le_interior,
    integral_candidateLeftNormalizedResidual_sq_interior_le]

/-- The canonical IF1 budget holds for the exact profile, with no numerical hypotheses. -/
theorem integral_canonicalResidual_leftWeighted_sq_le :
    (∫ x in (0 : ℝ)..5, canonicalResidual x ^ 2 / x ^ 4) ≤ leftResidualIntegralUpper := by
  exact (integral_canonicalResidual_leftWeighted_sq_le_of_candidate
    (η := 1 / 20000) (by norm_num)
    integral_candidateLeftNormalizedResidual_sq_le).trans
      (by norm_num [leftResidualIntegralUpper])

end DeGregorio.Certificates.Residual
