/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 0 to 2

The moment checks of the swirl arrays of the combined even fields 0 to 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `0` satisfies its four gradient moment budgets `traceQs 0` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS00 : traceMomentS 0 (traceQs 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `1` satisfies its four gradient moment budgets `traceQs 1` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS01 : traceMomentS 1 (traceQs 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `2` satisfies its four gradient moment budgets `traceQs 2` at
bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS02 : traceMomentS 2 (traceQs 2) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
