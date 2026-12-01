/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 9 to 11

The moment checks of the swirl arrays of the stored even fields 9 to 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `9` satisfies its four gradient moment budgets `opQs 9` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field09MomentS : evenOpMomentS 9 (opQs 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `10` satisfies its four gradient moment budgets `opQs 10`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field10MomentS : evenOpMomentS 10 (opQs 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `11` satisfies its four gradient moment budgets `opQs 11`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field11MomentS : evenOpMomentS 11 (opQs 11) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
