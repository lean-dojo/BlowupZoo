/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.ReadoutDict

/-!
# Nonnegative phase lengths

We prove `PhaseLengthsStatement`, the stage-schema leaf saying that at every generic stage the blend
and steer lengths divided by `Γ` are nonnegative and the kick range `λ_max` is positive.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves

open Protocol Skeleton

/-- At every generic stage `blendLen/Γ ≥ 0`, `steerLen/Γ ≥ 0` and `λ_max > 0`. -/
theorem PhaseLengthsStatement.proof : PhaseLengthsStatement := by
  intro d hG
  have hGam : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Gam := by
    rw [← ReadoutDict.readout_Gam_succ]; exact hG.sched.Gam_pos
  have hLam : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Lam := by
    rw [← ReadoutDict.readout_Lam_succ]; exact hG.sched.Lam_pos
  have hlam : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).lamMax := by
    rw [← ReadoutDict.readout_lamMax_succ]; exact hG.sched.lamMax_pos
  change 0 ≤ (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).blendLen /
        (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Gam ∧
    0 ≤ (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).steerLen /
        (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Gam ∧
    0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).lamMax
  rw [ReadoutDict.inputs_blendLen, ReadoutDict.inputs_steerLen]
  exact ⟨by positivity, by positivity, hlam⟩

end Leaves
end AffineCore
