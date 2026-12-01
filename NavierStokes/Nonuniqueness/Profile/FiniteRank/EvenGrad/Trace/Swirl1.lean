/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 3 to 5

The moment checks of the swirl arrays of the combined even fields 3 to 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `3` satisfies its four gradient moment budgets `traceQs 3` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS03 : traceMomentS 3 (traceQs 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `4` satisfies its four gradient moment budgets `traceQs 4` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS04 : traceMomentS 4 (traceQs 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `5` satisfies its four gradient moment budgets `traceQs 5` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS05 : traceMomentS 5 (traceQs 5) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
