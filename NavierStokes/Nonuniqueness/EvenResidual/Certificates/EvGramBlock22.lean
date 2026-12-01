/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.GramBlocks
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.GramBlocks -- shake: keep

/-!
# The even node sums of the nodes 1100 to 1149

The node sums of the nodes `1100` to `1149` (`evGramBlockLit22`), computed during elaboration
by `evGramBlockPack`; the kernel compares every slot with its node sum (`evGramBlock22_spec`).
Written by `Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The node sums of the nodes `1100` to `1149`. -/
def evGramBlockLit22 : ℕ := nat_literal% (evGramBlockPack 1100 50)

/-- The 384-bit signed slot `19 * s + a` of `evGramBlockLit22` stores the sum of `evNodeTerm s i a`
over nodes `1100 ≤ i < 1150`, for `s < 8` and `a < 19`. -/
theorem evGramBlock22_spec : EvGramBlockSpec evGramBlockLit22 1100 50 :=
  evGramBlockSpec_of_check (by decide +kernel)

end NavierStokes.Nonuniqueness.EvenResidual
