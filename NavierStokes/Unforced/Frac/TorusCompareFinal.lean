/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
import PDE.Analysis.Complex.Definitions

/-!
# The two comparison statements together give the closeness of the linearized problems

## Motivation

The transfer of the right inverse needs one statement: for small `T` the factored operators
of the linearized problem on the torus are close to those on `ℝ³`. The comparison modules
prove this in two halves, for the source part and for the seed part. This module joins
them. It serves the analogue with fractional dissipation of the comparison step of the torus
chain (question `unforced`).

## The idea

The proposition `FracComparisonSmall` asks, for every `δ > 0`, for one `T₀ > 0` below which
both `restrict ∘ (1 - shift)⁻¹ ∘ Lambda` and `restrict ∘ (1 - shift)⁻¹ ∘ seed` on the torus
are within `δ` of the operators on `ℝ³`. Each half gives its own threshold; the smaller of
the two serves both.

## Main results

* **all** `Breakdown.Periodic.fracComparisonSmall_of_parts`: for `α > 1`, if
  `FracLambdaComparison α` and `FracSeedComparison α` hold, then `FracComparisonSmall α`
  holds.

## Relations

The three propositions are in `NavierStokes.Unforced.Frac.StTorusStepCompare` and
`NavierStokes.Unforced.Frac.StTorusInverse`. The two hypotheses are proved in
`NavierStokes.Unforced.Frac.TorusCompareLambdaAssembly` and
`NavierStokes.Unforced.Frac.TorusCompareSeedAssembly`.
`NavierStokes.Unforced.Frac.TorusBlowupExports` applies the theorem, and
`Breakdown.Periodic.fracTorusBlowup_of_parts` takes the conclusion as a hypothesis.

## What stays open

Nothing inside the module.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

theorem fracComparisonSmall_of_parts (α : ℝ) (hα : 1 < α) (hL : FracLambdaComparison α hα)
    (hS : FracSeedComparison α hα) : FracComparisonSmall α hα := by
  intro F hK hG hD P k θ b E _ _ _ J ψ A hl hl1 hP hk hL2 hθ hθ1 hb δ hδ
  exact (hL F hK hG hD P k θ b A hl hl1 hP hk hL2 hθ hθ1 hb δ hδ).elim fun T₁ h₁ =>
    (hS F hK hG hD P k θ b E J ψ hl hl1 hP hk hL2 hθ hθ1 hb δ hδ).elim fun T₂ h₂ =>
      ⟨min T₁ T₂, lt_min h₁.1 h₂.1, fun T hT hT1 hTT Jt hJt =>
        ⟨h₁.2 T hT hT1 (lt_of_lt_of_le hTT (min_le_left _ _)),
          h₂.2 T hT hT1 (lt_of_lt_of_le hTT (min_le_right _ _)) Jt hJt⟩⟩

end Breakdown.Periodic
