/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 0 to 2

The moment checks of the swirl arrays of the stored even fields 0 to 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `0` satisfies its four gradient moment budgets `opQs 0` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field00MomentS : evenOpMomentS 0 (opQs 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `1` satisfies its four gradient moment budgets `opQs 1` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field01MomentS : evenOpMomentS 1 (opQs 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `2` satisfies its four gradient moment budgets `opQs 2` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field02MomentS : evenOpMomentS 2 (opQs 2) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
