/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The radial moments of the combined field 17

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The radial table of combined field `17` satisfies its five β/θ moment budgets
`momBound 17 0 j / 2^30`. -/
theorem momRadCheck_17 : momRadCheck 17 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
