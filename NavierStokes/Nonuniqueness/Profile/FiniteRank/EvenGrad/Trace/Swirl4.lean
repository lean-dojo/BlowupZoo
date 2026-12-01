/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 12 to 14

The moment checks of the swirl arrays of the combined even fields 12 to 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `12` satisfies its four gradient moment budgets `traceQs 12`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS12 : traceMomentS 12 (traceQs 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `13` satisfies its four gradient moment budgets `traceQs 13`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS13 : traceMomentS 13 (traceQs 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `14` satisfies its four gradient moment budgets `traceQs 14`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS14 : traceMomentS 14 (traceQs 14) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
