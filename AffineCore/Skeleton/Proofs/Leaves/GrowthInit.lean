/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.IndexAt

/-!
# The growth starts in its recovered bands

We prove `GrowthInitStatement`, the stage-schema leaf saying that at every generic stage the planted
state lies in the recovered bands of the growth boxes.
-/

public section

open Set

namespace AffineCore.Leaves

/-- At every generic stage the planted state lies in the recovered growth bands and in the compact
set of the growth boxes. -/
theorem GrowthInitStatement.proof : GrowthInitStatement := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst
    unfold AtStage.InitG
    intro pd
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hΓ := hst.sched.Gam_pos
    have hΛ := hst.sched.Lam_pos
    have hh : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).horizon := by
      have h1 := hst.growthFacts.taMax_nonneg
      have h2 := hst.growthFacts.taMax_fit
      change (Protocol.Readout.stageSetup pd (n + 1)).tin + _ ≤
        (Protocol.Readout.stageSetup pd (n + 1)).tin +
          (Protocol.Readout.inputs pd (n + 1)).horizon at h2
      linarith
    have hidx := (Skeleton.StageAux.IndexAt.stageIndex_window hst.hH
      (Skeleton.StageAux.IndexAt.tIn_lt_tIn_succ_of_sched W P N1 k (n + 1) hΓ hΛ hh)).2
    exact Skeleton.StageAux.InitGrowth.initG_growthList cG W P N1 k C hst.hH hidx
      (Skeleton.StageAux.InitGrowth.initCompatible_of_growthFacts hst.hcG hst.growthFacts)

end AffineCore.Leaves
