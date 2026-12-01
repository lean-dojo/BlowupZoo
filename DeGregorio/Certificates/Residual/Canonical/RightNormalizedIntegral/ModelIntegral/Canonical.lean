/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Assembly
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral
public import DeGregorio.Certificates.ScalarClosure

/-!
# The canonical right-normalized residual integral

The checked model sum supplies the final input to the ordinary-panel, endpoint,
and canonical-transfer estimates. The resulting bound concerns the exact
canonical residual on the entire right half of the support.
-/

@[expose] public section

open MeasureTheory

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The canonical IF2 integral satisfies its full `7 · 10⁻⁹` budget. -/
theorem integral_canonical_sq_le :
    (∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2) ≤ rightResidualIntegralUpper := by
  apply integral_canonical_sq_le_of_model
  simpa only [show (10 : ℝ) ^ 10 = 10000000000 by norm_num] using
    sum_integral_normalizedResidualModel_sq_le

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
