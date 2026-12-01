/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The swirl moments of the combined fields 10 to 14

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `10` satisfies its five β/θ moment budgets
`momBound 10 3 j / 2^30`. -/
theorem momSwCheck_10 : momSwCheck 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `11` satisfies its five β/θ moment budgets
`momBound 11 3 j / 2^30`. -/
theorem momSwCheck_11 : momSwCheck 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `12` satisfies its five β/θ moment budgets
`momBound 12 3 j / 2^30`. -/
theorem momSwCheck_12 : momSwCheck 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `13` satisfies its five β/θ moment budgets
`momBound 13 3 j / 2^30`. -/
theorem momSwCheck_13 : momSwCheck 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `14` satisfies its five β/θ moment budgets
`momBound 14 3 j / 2^30`. -/
theorem momSwCheck_14 : momSwCheck 14 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
