/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic

/-!
# Exact coefficient bounds for the origin panels

These checks use the existing frozen Hermite coefficient vector. They are
separated from the analytic estimates so their finite replay can be cached.
The denominators are the panel's left coordinate, with totalized division
on the first panel, whose constant coefficient is exactly zero.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- A complete-panel envelope for the first divided derivative. -/
theorem first_divided_coefficient_bound :
    ∀ i : Fin 800,
      |candidatePanelCoefficients (i.castAdd 7200) 0 0| / ((i.val : ℚ) / 800) ^ 2 +
        |candidatePanelCoefficients (i.castAdd 7200) 0 2| +
        2 * |candidatePanelCoefficients (i.castAdd 7200) 0 3| * ((i.val + 1 : ℚ) / 800) ≤
          1 / 25 := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
