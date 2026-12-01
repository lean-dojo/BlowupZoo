/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The polar moments of the combined field 17, rows 0 to 150

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The polar contribution of combined field `17` from rows `0 ≤ m < 151` satisfies its five moment
budgets `momBound 17 1 j / 2^30`. -/
theorem momPolCheck_17_0 : momPolCheck 17 0 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
