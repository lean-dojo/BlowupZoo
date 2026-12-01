/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Budget
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.PanelEnergy

/-!
# The normalized model integral on the ordinary right panels

The interval enclosure is integrated on every closed subcell, then summed over
panels 4,000 through 7,998. The exact integer certificate bounds the resulting
model energy by `6.2 · 10⁻⁹`. No agreement between neighboring polynomial models
is required: each model is integrated only on its own panel.
-/

@[expose] public section

open MeasureTheory
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The model energies on the 3,999 ordinary right panels total at most `6.2 · 10⁻⁹`. -/
theorem sum_integral_normalizedResidualModel_sq_le :
    (∑ i : Fin 3999,
      ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight (ordinaryPanel i),
        normalizedResidualModel (ordinaryPanel i) x ^ 2) ≤ 62 / 10000000000 := by
  apply le_trans _ modelIntegralBound_sum_le
  apply Finset.sum_le_sum
  intro i _
  exact integral_normalizedResidualModel_sq_le_modelIntegralBound (ordinaryPanel i)
    (ordinaryPanel_bounds i).2

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
