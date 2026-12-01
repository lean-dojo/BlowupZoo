/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The swirl moments of the combined fields 0 to 4

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `0` satisfies its five β/θ moment budgets
`momBound 0 3 j / 2^30`. -/
theorem momSwCheck_00 : momSwCheck 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `1` satisfies its five β/θ moment budgets
`momBound 1 3 j / 2^30`. -/
theorem momSwCheck_01 : momSwCheck 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `2` satisfies its five β/θ moment budgets
`momBound 2 3 j / 2^30`. -/
theorem momSwCheck_02 : momSwCheck 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `3` satisfies its five β/θ moment budgets
`momBound 3 3 j / 2^30`. -/
theorem momSwCheck_03 : momSwCheck 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `4` satisfies its five β/θ moment budgets
`momBound 4 3 j / 2^30`. -/
theorem momSwCheck_04 : momSwCheck 4 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
