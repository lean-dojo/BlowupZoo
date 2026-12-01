/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The swirl moments of the combined fields 5 to 9

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `5` satisfies its five β/θ moment budgets
`momBound 5 3 j / 2^30`. -/
theorem momSwCheck_05 : momSwCheck 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `6` satisfies its five β/θ moment budgets
`momBound 6 3 j / 2^30`. -/
theorem momSwCheck_06 : momSwCheck 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `7` satisfies its five β/θ moment budgets
`momBound 7 3 j / 2^30`. -/
theorem momSwCheck_07 : momSwCheck 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `8` satisfies its five β/θ moment budgets
`momBound 8 3 j / 2^30`. -/
theorem momSwCheck_08 : momSwCheck 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `9` satisfies its five β/θ moment budgets
`momBound 9 3 j / 2^30`. -/
theorem momSwCheck_09 : momSwCheck 9 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
