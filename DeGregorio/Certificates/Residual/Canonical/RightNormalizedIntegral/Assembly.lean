/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.PanelEnergy
public import DeGregorio.Certificates.ScalarClosure

/-!
# Combining the two parts of the right-normalized integral

Ordinary panels use quadratic velocity models; the endpoint panel uses the
logarithmic expansion. Their error budgets leave room for the final transfer
from the rounded candidate to the canonical spline. The sole input here is
the finite sum of the ordinary models' squared integrals.
-/

@[expose] public noncomputable section

open MeasureTheory
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The ordinary model budget and the checked endpoint estimate bound the candidate IF2 integral
`∫₅¹⁰ (F_c/(x - 10))²` by `139/(2 · 10¹⁰)`. -/
theorem integral_candidate_sq_le_of_model
    (hmodel : (∑ i : Fin 3999,
      ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight (ordinaryPanel i),
        normalizedResidualModel (ordinaryPanel i) x ^ 2) ≤ 62 / 10 ^ 10) :
    (∫ x in (5 : ℝ)..10, candidateRightNormalizedResidual x ^ 2) ≤
      139 / 20000000000 := by
  have hord := integral_candidate_sq_ordinary_le_of_model hmodel
  have hend := integral_candidateRightNormalizedResidual_sq_last_le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_candidateRightNormalizedResidual_sq 5 (7999 / 800))
    (intervalIntegrable_candidateRightNormalizedResidual_sq (7999 / 800) 10)]
  exact (add_le_add hord hend).trans (by norm_num)

/-- With the ordinary model budget certified, the canonical IF2 integral is at most `7 · 10⁻⁹`. -/
theorem integral_canonical_sq_le_of_model
    (hmodel : (∑ i : Fin 3999,
      ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight (ordinaryPanel i),
        normalizedResidualModel (ordinaryPanel i) x ^ 2) ≤ 62 / 10 ^ 10) :
    (∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2) ≤
      rightResidualIntegralUpper := by
  have h := integral_canonicalResidual_rightWeighted_sq_le_of_candidate
    (η := 1 / 1000) (by norm_num) (integral_candidate_sq_le_of_model hmodel)
  exact h.trans (by norm_num [rightResidualIntegralUpper])

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
