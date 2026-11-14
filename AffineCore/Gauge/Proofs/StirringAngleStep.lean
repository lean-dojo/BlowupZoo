/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.StirringAngleRow

/-!
# Proposition 4.11, row E7ψ: the induction step for the stirring angle

The step of Proposition 4.11 for row E7ψ, the stirring angle, given rows E7θ and E5 at order `n + 1`
(`StirringAngleStepStatement.proof`). It applies the leaf `V7_psi` at every stage.
-/

public section

namespace AffineCore

/-- The induction step for row E7ψ of Proposition 4.11: given rows E7θ and E5 at order `n + 1`,
the stirring angle is laddered to order `n + 1` at every stage. -/
theorem StirringAngleStepStatement.proof : StirringAngleStepStatement :=
  fun run H C n hI hth h5 l hl ↦
    StirringAngleRowStatement.proof run H C n l hI hl (hth l hl) (h5 l hl)

end AffineCore
