/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 3 to 5

The moment checks of the swirl arrays of the stored even fields 3 to 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `3` satisfies its four gradient moment budgets `opQs 3` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field03MomentS : evenOpMomentS 3 (opQs 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `4` satisfies its four gradient moment budgets `opQs 4` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field04MomentS : evenOpMomentS 4 (opQs 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `5` satisfies its four gradient moment budgets `opQs 5` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field05MomentS : evenOpMomentS 5 (opQs 5) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
