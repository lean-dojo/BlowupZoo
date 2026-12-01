/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.ResidualWeightsPart0
public import NavierStokes.Nonuniqueness.Profile.Certificates.ResidualWeightsPart1

/-!
# The stored sine-weight bounds of the residual rule

The two checked ranges cover every node, so each stored bound equals its definition from the
stored cosines (`thetaWeight_check`), and every sine-rule weight of the residual rule is at most
its stored bound over `612 · 2 ^ 100` (`quarterSinWeight_le_thetaWeight`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CAS.Analysis

/-- At all `613` nodes `n π / 1224`, the stored `128`-bit numerator equals
`sinWeightUpper 612 100 thetaCosWord n`, whose normalization is `612 * 2^100`.
The upper-bound comparison with the real sine-rule weight is a separate consequence. -/
theorem thetaWeight_check (n : Fin 613) :
    thetaWeight n = sinWeightUpper 612 100 thetaCosWord n := by
  have h := rangeAll_append thetaWeight_range0 thetaWeight_range1
  exact forall_of_rangeAll h n

/-- Every sine-rule weight of the residual rule is at most its stored bound. -/
theorem quarterSinWeight_le_thetaWeight (n : Fin 613) :
    quarterSinWeight 612 n ≤ (thetaWeight n : ℝ) / (612 * 2 ^ 100) := by
  rw [thetaWeight_check]
  exact quarterSinWeight_le_sinWeightUpper_thetaCosWord n

end NavierStokes.SpectralProfile
