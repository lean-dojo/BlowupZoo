/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart0Sub0
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart0Sub1
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart0Sub2
public import
  NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart0Sub3

/-!
# The stored upper sine-weight bounds at the `β` nodes 0 to 602

Each stored upper bound in this range equals its definition from the stored cosines, checked with
`cega [fast]` in four sub-ranges (`BetaSinWeightUpperPart0Sub*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `0 ≤ n < 603`, the stored upper sine-weight numerators `betaWeightUpper n`, with
denominator `1806 * 2^100`, equal `sinWeightUpper 1806 100 betaCosWord n`. -/
theorem betaWeightUpper_range0 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightUpper n = sinWeightUpper 1806 100 betaCosWord n)
      0 603 := by
  have h01 := rangeAll_append betaWeightUpper_range0_sub0 betaWeightUpper_range0_sub1
  have h23 := rangeAll_append betaWeightUpper_range0_sub2 betaWeightUpper_range0_sub3
  exact rangeAll_append h01 h23

end NavierStokes.Nonuniqueness.Determinant
