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
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionAngles

/-!
# Regular inputs of a generic stage

We prove `RegularInputsStatement`, the stage-schema leaf saying that the inputs of every generic
stage are `RegularInputs`: the profile facts, nonnegative thresholds, nonzero frequencies,
nonnegative rates `Γ` and `Λ` and a nonnegative blend length, which make the stage fields regular.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves

open Protocol Skeleton

/-- The inputs of every generic stage in standing are regular. -/
theorem RegularInputsStatement.proof : RegularInputsStatement := by
  intro d hG
  have hGam : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Gam := by
    rw [← ReadoutDict.readout_Gam_succ]; exact hG.sched.Gam_pos
  have hLam : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Lam := by
    rw [← ReadoutDict.readout_Lam_succ]; exact hG.sched.Lam_pos
  refine ⟨profileFacts_of_admissible hG.hP, thresholdsOfRecord_nonneg, fun i ↦
      ?_, hGam.le, hLam.le, ?_⟩
  · change (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P.Nlay ⟨i.val, i.isLt⟩ ≠ 0
    rw [ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j i.val i.isLt]
    exact AffineCore.StageAnalysis.SteerReductionAnglesStatement.N_ne_zero d.P d.N1 d.k
        hG.sched.logGain_pos (by omega)
  · change 0 ≤ (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).blendLen /
        (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Gam
    rw [ReadoutDict.inputs_blendLen]
    positivity

end Leaves
end AffineCore
