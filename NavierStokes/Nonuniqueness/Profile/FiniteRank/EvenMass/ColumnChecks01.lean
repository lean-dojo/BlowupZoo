/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns

/-!
# The checks of the stored columns 80 to 149 of component 0

The stored chunks hold the columns of `massHatPlus` computed from the rounded
coefficients (kernel reduction in one declaration, which shares the coefficients).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

set_option maxRecDepth 100000 in
/-- Stored Gram columns `80 ≤ l < 150` of component `0` equal `massHatColumn 0 l`, with reversed row
order in 368-bit slots. -/
theorem massChunks0_check1 : massChunksCheckOf massChunks0 0 10 9 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
