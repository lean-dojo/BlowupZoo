/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks

/-!
# The swirl moments of the combined fields 15 to 18

Kernel reduction of the moment checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `15` satisfies its five β/θ moment budgets
`momBound 15 3 j / 2^30`. -/
theorem momSwCheck_15 : momSwCheck 15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `16` satisfies its five β/θ moment budgets
`momBound 16 3 j / 2^30`. -/
theorem momSwCheck_16 : momSwCheck 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `17` satisfies its five β/θ moment budgets
`momBound 17 3 j / 2^30`. -/
theorem momSwCheck_17 : momSwCheck 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl table of combined field `18` satisfies its five β/θ moment budgets
`momBound 18 3 j / 2^30`. -/
theorem momSwCheck_18 : momSwCheck 18 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
