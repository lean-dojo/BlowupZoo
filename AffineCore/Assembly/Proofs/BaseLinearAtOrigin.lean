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
# Proposition 7.1 (e): the base at the origin

Part (e) of Proposition 7.1, which lists what the base fields do, for every readout in standing with
Theorem A (`BaseLinearAtOriginStatement.proof`). The work is in `BaseFacts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

namespace AffineCore.Assembly

open BaseFacts

/-- Proposition 7.1 (e). For every readout in standing with Theorem A, `∇θ_base(0) = -A₀ ê₀(t)` and
`∇u_base(0) = ψ' R`, and for `t ≥ 1` the base temperature is `-A₀ ⟨ê₀(t), x⟩` on the ball of radius
`2` intersected with the base strip. -/
theorem BaseLinearAtOriginStatement.proof : BaseLinearAtOriginStatement := by
  intro W A C P B ε N1 k S h
  have hA : P.Admissible := h.skel.admissible
  refine ⟨fun t _ ↦ ⟨hasFDerivAt_baseTheta_origin hA S t,
      hasFDerivAt_baseU_origin hA S t⟩,
    fun t _ ht1 x hx ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  rw [Metric.mem_ball, dist_zero_right] at hx1
  exact baseTheta_linear_cell hA S ht1 hx1 hx2

end AffineCore.Assembly
