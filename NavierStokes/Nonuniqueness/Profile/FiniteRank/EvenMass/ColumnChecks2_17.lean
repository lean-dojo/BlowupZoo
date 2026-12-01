/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns

/-!
# The check of the stored columns 136 to 143 of component 2

The stored chunk holds the columns of `massHatPlus` computed from the rounded coefficients
(kernel reduction; one chunk per module keeps the kernel cache small).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

set_option maxRecDepth 100000 in
/-- Stored columns `136 ≤ l < 144` of Gram component `2` equal `massHatColumn 2 l`, with reversed
row order in 368-bit slots. -/
theorem massChunk2_17_check : massHatColumnsCheck 2 136 8 massChunk2_17 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
