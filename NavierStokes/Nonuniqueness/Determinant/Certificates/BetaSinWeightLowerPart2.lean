/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart2Sub0
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart2Sub1
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart2Sub2
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart2Sub3

/-!
# The stored lower sine-weight bounds at the `β` nodes 1205 to 1806

Each stored lower bound in this range equals its definition from the stored cosines and is positive,
checked with `cega [fast]` in four sub-ranges (`BetaSinWeightLowerPart2Sub*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `1205 ≤ n < 1807`, the stored lower sine-weight numerators `betaWeightLower n`, with
denominator `1806 * 2^100`, equal `sinWeightLower 1806 100 betaCosWord n` and are positive. -/
theorem betaWeightLower_range2 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧
      0 < betaWeightLower n)
      1205 602 := by
  have h01 := rangeAll_append betaWeightLower_range2_sub0 betaWeightLower_range2_sub1
  have h23 := rangeAll_append betaWeightLower_range2_sub2 betaWeightLower_range2_sub3
  exact rangeAll_append h01 h23

end NavierStokes.Nonuniqueness.Determinant
