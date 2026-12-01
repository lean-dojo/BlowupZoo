/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1
import AffineCore.Skeleton.Framework.StageAux.Stage1Closed

/-!
# Proposition 4.7

We prove `FirstStageGrowthStatement`, growth and blend of the first stage: up to `t₁` the feedbacks
and `ψ` vanish, the amplitudes grow exactly by `e^{Γ₁ (t - t_in)}` from the seed, the target is hit
at `t_a = t_in + L₁/Γ₁` and the amplitude at `t₁` is `e` times the target.
-/

public section

namespace AffineCore.StageAnalysis

/-- Proposition 4.7 holds for the protocol readout when the first stage has no default. -/
theorem FirstStageGrowthStatement.proof : FirstStageGrowthStatement :=
  Skeleton.StageAux.Stage1Closed.firstStageGrowthStatement

end AffineCore.StageAnalysis
