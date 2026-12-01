/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The polar moments of the combined field 10, rows 151 to 301

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The polar contribution of combined field `10` from rows `151 ≤ m < 302` satisfies its five
moment budgets `momBound 10 2 j / 2^30`. -/
theorem momPolCheck_10_1 : momPolCheck 10 1 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
