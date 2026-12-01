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
# The even node sums of the nodes 750 to 799

The node sums of the nodes `750` to `799` (`evGramBlockLit15`), computed during elaboration
by `evGramBlockPack`; the kernel compares every slot with its node sum (`evGramBlock15_spec`).
Written by `Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The node sums of the nodes `750` to `799`. -/
def evGramBlockLit15 : ℕ := nat_literal% (evGramBlockPack 750 50)

/-- The 384-bit signed slot `19 * s + a` of `evGramBlockLit15` stores the sum of `evNodeTerm s i a`
over nodes `750 ≤ i < 800`, for `s < 8` and `a < 19`. -/
theorem evGramBlock15_spec : EvGramBlockSpec evGramBlockLit15 750 50 :=
  evGramBlockSpec_of_check (by decide +kernel)

end NavierStokes.Nonuniqueness.EvenResidual
