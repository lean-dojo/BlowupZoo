/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 9 to 11

The moment checks of the swirl arrays of the combined even fields 9 to 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `9` satisfies its four gradient moment budgets `traceQs 9` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS09 : traceMomentS 9 (traceQs 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `10` satisfies its four gradient moment budgets `traceQs 10`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS10 : traceMomentS 10 (traceQs 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `11` satisfies its four gradient moment budgets `traceQs 11`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS11 : traceMomentS 11 (traceQs 11) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
