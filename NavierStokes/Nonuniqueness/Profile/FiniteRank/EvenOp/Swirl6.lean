/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 17 to 18

The moment checks of the swirl arrays of the stored even fields 17 to 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `17` satisfies its four gradient moment budgets `opQs 17`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field17MomentS : evenOpMomentS 17 (opQs 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `18` satisfies its four gradient moment budgets `opQs 18`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field18MomentS : evenOpMomentS 18 (opQs 18) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
