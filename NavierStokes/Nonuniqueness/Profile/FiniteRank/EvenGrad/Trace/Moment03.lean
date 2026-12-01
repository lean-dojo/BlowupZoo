/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Data

/-!
# Moment checks of the combined even field 3

The coefficient sums and the moment checks of the radial and polar arrays of the combined even
field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- Combined field `3` satisfies the weighted coefficient budget `combinedC0` and its four
radial/polar gradient-moment budgets `traceQs 3` at bound scale `2^30`, using 175-bit rows at
coefficient scale `2^76`. -/
theorem traceMomentX03 : traceMomentX 3 (traceQs 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
