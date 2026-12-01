/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 6 to 8

The moment checks of the swirl arrays of the combined even fields 6 to 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `6` satisfies its four gradient moment budgets `traceQs 6` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS06 : traceMomentS 6 (traceQs 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `7` satisfies its four gradient moment budgets `traceQs 7` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS07 : traceMomentS 7 (traceQs 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `8` satisfies its four gradient moment budgets `traceQs 8` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS08 : traceMomentS 8 (traceQs 8) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
