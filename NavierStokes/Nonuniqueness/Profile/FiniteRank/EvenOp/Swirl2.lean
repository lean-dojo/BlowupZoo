/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 6 to 8

The moment checks of the swirl arrays of the stored even fields 6 to 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `6` satisfies its four gradient moment budgets `opQs 6` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field06MomentS : evenOpMomentS 6 (opQs 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `7` satisfies its four gradient moment budgets `opQs 7` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field07MomentS : evenOpMomentS 7 (opQs 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `8` satisfies its four gradient moment budgets `opQs 8` at
bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field08MomentS : evenOpMomentS 8 (opQs 8) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
