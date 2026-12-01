/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualRowBudgets
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramNodes

/-!
# The checked pairings of the lower family

The row budgets of the lower family with the stored pairings of every node and their kernel checks
(`ResidualNodes`), as a `Shifted.ResidualNodes family`. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- **The row budgets of the family with the pairings of every node.** -/
def residualNodes : ResidualNodes family :=
  { residualRowBudgets with
    nodeLit := nodeLitN
    nodeLit_check := nodeLitN_check }

end NavierStokes.Nonuniqueness.Shifted.Lower
