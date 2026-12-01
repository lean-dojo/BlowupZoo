/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramBlocks
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualPairings
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramBlocks -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualPairings -- shake: keep

/-!
# The residual node sums of the upper family, nodes 1000 to 1049

The node sums of the nodes `1000` to `1049` (`gramBlockLit20`), computed during elaboration by
`gramBlockPack`; the kernel compares every slot with its node sum (`gramBlock20_spec`). Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The node sums of the nodes `1000` to `1049`. -/
def gramBlockLit20 : ℕ := nat_literal% (gramBlockPack residualNodes 1000 50)

/-- The block literal stores the node sums of its nodes. -/
theorem gramBlock20_spec : GramBlockSpec residualNodes gramBlockLit20 1000 50 :=
  gramBlockSpec_of_check residualNodes (by decide +kernel)

end NavierStokes.Nonuniqueness.Shifted.Upper
