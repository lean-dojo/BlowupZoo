/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.GradientAmplitudeRow

/-!
# Proposition 4.11, row E7A: the induction step for the gradient amplitudes

The step of Proposition 4.11 for row E7A, the gradient amplitudes of the landed layers, given rows
E2 (lengths) and E3 (amplitudes) at order `n + 1` (`GradientAmplitudeStepStatement.proof`). It
applies the leaf `V7_A` at every stage.
-/

public section

namespace AffineCore

/-- The induction step for row E7A of Proposition 4.11: given rows E2 and E3 at order `n + 1`, the
gradient amplitudes of the landed layers are laddered to order `n + 1` at every stage. -/
theorem GradientAmplitudeStepStatement.proof : GradientAmplitudeStepStatement :=
  fun run H C n hI hz h3 l hl ↦
    GradientAmplitudeRowStatement.proof run H C n l hI hl (hz l hl) (h3 l hl)

end AffineCore
