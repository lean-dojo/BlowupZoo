/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.GramCheck
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.DefectCheck

/-!
# The Gram enclosures of the upper family

The node sums, the Gram and defect centers and their checks of the upper family as a
`Shifted.ResidualGrams family`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- **The checked pairings of the family with its node sums and enclosures.** -/
def residualGrams : ResidualGrams family :=
  { residualNodes with
    gramLit := gramBlockLitN
    gramLit_spec := gramBlocksSpec
    gramCenterLit := gramCenterLit
    defCenterLit := defCenterLit
    gramEntries_check := gramEntries_check
    defEntries_check := defEntries_check }

end NavierStokes.Nonuniqueness.Shifted.Upper
