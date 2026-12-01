/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart0Sub0
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart0Sub1
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart0Sub2
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart0Sub3

/-!
# The stored lower sine-weight bounds at the `β` nodes 0 to 602

Each stored lower bound in this range equals its definition from the stored cosines and is positive,
checked with `cega [fast]` in four sub-ranges (`BetaSinWeightLowerPart0Sub*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `0 ≤ n < 603`, the stored lower sine-weight numerators `betaWeightLower n`, with
denominator `1806 * 2^100`, equal `sinWeightLower 1806 100 betaCosWord n` and are positive. -/
theorem betaWeightLower_range0 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧
      0 < betaWeightLower n)
      0 603 := by
  have h01 := rangeAll_append betaWeightLower_range0_sub0 betaWeightLower_range0_sub1
  have h23 := rangeAll_append betaWeightLower_range0_sub2 betaWeightLower_range0_sub3
  exact rangeAll_append h01 h23

end NavierStokes.Nonuniqueness.Determinant
