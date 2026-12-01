/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns

/-!
# The check of the stored columns 120 to 127 of component 2

The stored chunk holds the columns of `massHatPlus` computed from the rounded coefficients
(kernel reduction; one chunk per module keeps the kernel cache small).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

set_option maxRecDepth 100000 in
/-- Stored columns `120 ≤ l < 128` of Gram component `2` equal `massHatColumn 2 l`, with reversed
row order in 368-bit slots. -/
theorem massChunk2_15_check : massHatColumnsCheck 2 120 8 massChunk2_15 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
