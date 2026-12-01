/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Assembly

/-!
# Trace test of the combined even fields at the `β` row 436

The summed squared node matrices of the 19 combined even fields at the `β` row 436 and the `θ`
nodes of stride 2 are at most `σ²` for `σ = 12221857831492246`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- At β row `436` and θ stride `2`, the sum of squared integer entries of the 19 combined gradient
node matrices is at most `12221857831492246^2`. -/
theorem traceRow436_check : traceRowCheck (436, 2, 12221857831492246) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
