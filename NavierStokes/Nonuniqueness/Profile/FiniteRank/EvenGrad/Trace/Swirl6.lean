/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 17 to 18

The moment checks of the swirl arrays of the combined even fields 17 to 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `17` satisfies its four gradient moment budgets `traceQs 17`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS17 : traceMomentS 17 (traceQs 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `18` satisfies its four gradient moment budgets `traceQs 18`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS18 : traceMomentS 18 (traceQs 18) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
