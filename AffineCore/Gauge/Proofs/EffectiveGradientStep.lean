/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.EffectiveGradientRow

/-!
# Proposition 4.11, row E7G: the induction step for the effective gradients

The step of Proposition 4.11 for row E7G, the effective gradients `calG`, given rows E7θ and E7A at
order `n + 1` (`EffectiveGradientStepStatement.proof`). It applies the leaf `V7_G` at every stage.
-/

public section

namespace AffineCore

/-- The induction step for row E7G of Proposition 4.11: given rows E7θ and E7A at order `n + 1`,
the effective gradients are laddered to order `n + 1` at every stage. -/
theorem EffectiveGradientStepStatement.proof : EffectiveGradientStepStatement :=
  fun run H C n hI hth hA l hl ↦
    EffectiveGradientRowStatement.proof run H C n l hI hl (hth l hl) (hA l hl)

end AffineCore
