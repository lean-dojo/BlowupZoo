/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The polar moments of the combined field 15, rows 151 to 301

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The polar contribution of combined field `15` from rows `151 ≤ m < 302` satisfies its five
moment budgets `momBound 15 2 j / 2^30`. -/
theorem momPolCheck_15_1 : momPolCheck 15 1 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
