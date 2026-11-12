/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.AmplitudeMatrixBound
import AffineCore.Gauge.Proofs.TopPairRow

/-!
# Proposition 4.11, row E6: the induction step for the top pair

The step of Proposition 4.11 for row E6, the top pair `Y = (Θ, Ω̂)` of each stage, which solves the
linear system `Y' = [[0, â], [b̂, 0]] Y` (Lemma 4.17 (viii)) (`TopPairStepStatement.proof`). The
leaf `V6_coeff` bounds the derivatives of the coefficient matrix, and `V6_main` turns those bounds
into row E6 through the linear propagator.
-/

public section

namespace AffineCore

/-- The induction step for row E6 of Proposition 4.11: if every row holds to order `n`, the top
pair of each stage is laddered to order `n + 1`. -/
theorem TopPairStepStatement.proof : TopPairStepStatement :=
  fun run H C n hI l hl ↦ TopPairRowStatement.proof run H C n l hI hl
    (AmplitudeMatrixBoundStatement.proof run H C n l hI hl)

end AffineCore
