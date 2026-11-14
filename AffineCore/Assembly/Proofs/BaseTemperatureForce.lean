/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Base
import AffineCore.Assembly.Construction.BaseFacts

/-!
# Proposition 7.1 (c): the temperature force of the base

Part (c) of Proposition 7.1, which lists what the base fields do, for every readout in standing with
Theorem A (`BaseTemperatureForceStatement.proof`). The work is in `BaseFacts`. The assembly of
Theorem 1 does not use this result.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

namespace AffineCore.Assembly

open BaseFacts

/-- Proposition 7.1 (c). For every readout in standing with Theorem A, the base temperature force is
`η'(t) (θ^♯ - θ_in)`, odd, supported in the ball of radius `R₀`, and zero for `t > 1`. -/
theorem BaseTemperatureForceStatement.proof : BaseTemperatureForceStatement := by
  intro W A C P B ε N1 k S h
  have hA : P.Admissible := h.skel.admissible
  have hB : IsStirring S := isStirring_of_lemmaSFacts h.skel.facts
  exact ⟨fun t ht x ↦ forceThetaBase_eq hA hB ht x, forceThetaBase_odd hA hB,
    fun t ht ↦ forceThetaBase_tsupport hA hB ht,
    fun t ht ht1 x ↦ forceThetaBase_eq_zero hA hB ht ht1 x⟩

end AffineCore.Assembly
