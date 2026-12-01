/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 15 to 16

The moment checks of the swirl arrays of the stored even fields 15 to 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `15` satisfies its four gradient moment budgets `opQs 15`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field15MomentS : evenOpMomentS 15 (opQs 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `16` satisfies its four gradient moment budgets `opQs 16`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field16MomentS : evenOpMomentS 16 (opQs 16) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
