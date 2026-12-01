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
# The even node sums of the nodes 800 to 849

The node sums of the nodes `800` to `849` (`evGramBlockLit16`), computed during elaboration
by `evGramBlockPack`; the kernel compares every slot with its node sum (`evGramBlock16_spec`).
Written by `Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The node sums of the nodes `800` to `849`. -/
def evGramBlockLit16 : ℕ := nat_literal% (evGramBlockPack 800 50)

/-- The 384-bit signed slot `19 * s + a` of `evGramBlockLit16` stores the sum of `evNodeTerm s i a`
over nodes `800 ≤ i < 850`, for `s < 8` and `a < 19`. -/
theorem evGramBlock16_spec : EvGramBlockSpec evGramBlockLit16 800 50 :=
  evGramBlockSpec_of_check (by decide +kernel)

end NavierStokes.Nonuniqueness.EvenResidual
