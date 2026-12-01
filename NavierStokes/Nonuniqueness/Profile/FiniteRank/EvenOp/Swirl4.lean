/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data

/-!
# Swirl moment checks of the stored even fields 12 to 14

The moment checks of the swirl arrays of the stored even fields 12 to 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `12` satisfies its four gradient moment budgets `opQs 12`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field12MomentS : evenOpMomentS 12 (opQs 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `13` satisfies its four gradient moment budgets `opQs 13`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field13MomentS : evenOpMomentS 13 (opQs 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The swirl array of stored even field `14` satisfies its four gradient moment budgets `opQs 14`
at bound scale `2^30`, with coefficient scale `2^36`. -/
theorem field14MomentS : evenOpMomentS 14 (opQs 14) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
