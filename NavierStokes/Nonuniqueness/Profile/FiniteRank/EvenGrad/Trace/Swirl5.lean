/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Swirl moment checks of the combined even fields 15 to 16

The moment checks of the swirl arrays of the combined even fields 15 to 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `15` satisfies its four gradient moment budgets `traceQs 15`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS15 : traceMomentS 15 (traceQs 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of combined field `16` satisfies its four gradient moment budgets `traceQs 16`
at bound scale `2^30`, with coefficient scale `2^76`. -/
theorem traceMomentS16 : traceMomentS 16 (traceQs 16) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
