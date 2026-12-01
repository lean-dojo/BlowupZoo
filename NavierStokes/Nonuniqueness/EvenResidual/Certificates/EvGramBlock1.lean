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
# The even node sums of the nodes 50 to 99

The node sums of the nodes `50` to `99` (`evGramBlockLit1`), computed during elaboration
by `evGramBlockPack`; the kernel compares every slot with its node sum (`evGramBlock1_spec`).
Written by `Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The node sums of the nodes `50` to `99`. -/
def evGramBlockLit1 : ℕ := nat_literal% (evGramBlockPack 50 50)

/-- The 384-bit signed slot `19 * s + a` of `evGramBlockLit1` stores the sum of `evNodeTerm s i a`
over nodes `50 ≤ i < 100`, for `s < 8` and `a < 19`. -/
theorem evGramBlock1_spec : EvGramBlockSpec evGramBlockLit1 50 50 :=
  evGramBlockSpec_of_check (by decide +kernel)

end NavierStokes.Nonuniqueness.EvenResidual
