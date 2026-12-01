/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart1Sub0
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart1Sub1
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart1Sub2
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart1Sub3

/-!
# The stored lower sine-weight bounds at the `β` nodes 603 to 1204

Each stored lower bound in this range equals its definition from the stored cosines and is positive,
checked with `cega [fast]` in four sub-ranges (`BetaSinWeightLowerPart1Sub*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `603 ≤ n < 1205`, the stored lower sine-weight numerators `betaWeightLower n`, with
denominator `1806 * 2^100`, equal `sinWeightLower 1806 100 betaCosWord n` and are positive. -/
theorem betaWeightLower_range1 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧
      0 < betaWeightLower n)
      603 602 := by
  have h01 := rangeAll_append betaWeightLower_range1_sub0 betaWeightLower_range1_sub1
  have h23 := rangeAll_append betaWeightLower_range1_sub2 betaWeightLower_range1_sub3
  exact rangeAll_append h01 h23

end NavierStokes.Nonuniqueness.Determinant
