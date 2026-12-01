/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart2Sub0
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart2Sub1
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart2Sub2
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart2Sub3

/-!
# The stored upper sine-weight bounds at the `β` nodes 1205 to 1806

Each stored upper bound in this range equals its definition from the stored cosines, checked with
`cega [fast]` in four sub-ranges (`BetaSinWeightUpperPart2Sub*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `1205 ≤ n < 1807`, the stored upper sine-weight numerators `betaWeightUpper n`, with
denominator `1806 * 2^100`, equal `sinWeightUpper 1806 100 betaCosWord n`. -/
theorem betaWeightUpper_range2 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightUpper n = sinWeightUpper 1806 100 betaCosWord n)
      1205 602 := by
  have h01 := rangeAll_append betaWeightUpper_range2_sub0 betaWeightUpper_range2_sub1
  have h23 := rangeAll_append betaWeightUpper_range2_sub2 betaWeightUpper_range2_sub3
  exact rangeAll_append h01 h23

end NavierStokes.Nonuniqueness.Determinant
