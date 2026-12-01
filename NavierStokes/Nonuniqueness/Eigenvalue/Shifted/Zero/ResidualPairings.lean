/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualRowBudgets
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramNodes
public import NavierStokes.Nonuniqueness.Determinant.ResidualShardsStored

/-!
# The checked pairings of the zero family

The row budgets of the zero family with the stored pairings of every node of the route and their
kernel checks (`Determinant.resNodeLitN`, `Determinant.resNode_check`), as a
`Shifted.ResidualNodes family`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

/-- **The row budgets of the family with the pairings of every node.** -/
def residualNodes : ResidualNodes family :=
  { residualRowBudgets with
    nodeLit := Determinant.resNodeLitN
    nodeLit_check := Determinant.resNode_check }

end NavierStokes.Nonuniqueness.Shifted.Zero
