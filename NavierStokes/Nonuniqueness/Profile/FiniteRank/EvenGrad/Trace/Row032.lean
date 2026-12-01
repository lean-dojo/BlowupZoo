/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Assembly

/-!
# Trace test of the combined even fields at the `β` row 32

The summed squared node matrices of the 19 combined even fields at the `β` row 32 and the `θ`
nodes of stride 2 are at most `σ²` for `σ = 112927189213858441216`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

set_option maxRecDepth 100000 in
/-- At β row `32` and θ stride `2`, the sum of squared integer entries of the 19 combined gradient
node matrices is at most `112927189213858441216^2`. -/
theorem traceRow032_check : traceRowCheck (32, 2, 112927189213858441216) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
