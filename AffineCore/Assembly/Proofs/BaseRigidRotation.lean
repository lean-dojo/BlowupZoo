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
# Proposition 7.1 (b): the base is a rigid rotation on its core

Part (b) of Proposition 7.1, which lists what the base fields do, for every readout in standing with
Theorem A (`BaseRigidRotationStatement.proof`). The work is in `BaseFacts`. The assembly of
Theorem 1 does not use this result.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

namespace AffineCore.Assembly

open BaseFacts

/-- Proposition 7.1 (b). For every readout in standing with Theorem A, on the ball of radius
`R₀ + 1` the base velocity is `ψ' R x` with vorticity `2ψ'`, the base vorticity has integral zero,
and the profile form is carried by the base flow with no force. -/
theorem BaseRigidRotationStatement.proof : BaseRigidRotationStatement := by
  intro W A C P B ε N1 k S h
  have hA : P.Admissible := h.skel.admissible
  have hB : IsStirring S := isStirring_of_lemmaSFacts h.skel.facts
  exact ⟨fun t _ ↦ contDiff_const.mul hA.H_smooth,
    fun t _ x hx ↦ ⟨baseU_eq_rotGen hA S t hx, hasFDerivAt_baseU hA S t hx,
      baseOmega_eq hA S t hx⟩,
    fun t _ ↦ baseOmega_integral_eq_zero hA S t, baseTheta0_contDiffOn hA hB,
    fun t ht x ↦ ⟨baseTheta0_differentiableWithinAt_time hA hB ht x,
      baseTheta0_differentiableAt hA S t x, baseTheta0_corotation hA hB ht x⟩⟩

end AffineCore.Assembly
