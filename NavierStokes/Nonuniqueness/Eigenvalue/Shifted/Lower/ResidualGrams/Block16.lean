/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramBlocks
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualPairings
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramBlocks -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualPairings -- shake: keep

/-!
# The residual node sums of the lower family, nodes 800 to 849

The node sums of the nodes `800` to `849` (`gramBlockLit16`), computed during elaboration by
`gramBlockPack`; the kernel compares every slot with its node sum (`gramBlock16_spec`). Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The node sums of the nodes `800` to `849`. -/
def gramBlockLit16 : ℕ := nat_literal% (gramBlockPack residualNodes 800 50)

/-- The block literal stores the node sums of its nodes. -/
theorem gramBlock16_spec : GramBlockSpec residualNodes gramBlockLit16 800 50 :=
  gramBlockSpec_of_check residualNodes (by decide +kernel)

end NavierStokes.Nonuniqueness.Shifted.Lower
