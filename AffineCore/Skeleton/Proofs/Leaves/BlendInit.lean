/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.InitBlendSteer
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.RigidBase
import AffineCore.Framework.ODE.Hitting

/-!
# The blend starts in its recovered bands

We prove `BlendInitStatement`, the stage-schema leaf saying that at every generic stage the state at
the hit time `t_a` lies in the recovered bands of the blend boxes.
-/

public section

open Set

namespace AffineCore.Leaves

/-- At every generic stage, given a growth run in its recovered bands that hits the target at `t_a`,
the state at `t_a` lies in the recovered blend bands. -/
theorem BlendInitStatement.proof : BlendInitStatement := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst
    unfold AtStage.InitB
    intro pd Sset hG hgsol hhit
    have hc := Skeleton.StageAux.InitBlendSteer.InitBCompatible.of_facts hst.initBS
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hmem : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem hc.tin_le_thor
    refine Skeleton.StageAux.InitBlendSteer.initB_lists cG cB pd (Nat.succ_pos n) hc
        (hG _ hmem) hhit ?_
    intro h1
    have h1' : n + 1 = 1 := h1
    have hn : n = 0 := by omega
    subst hn
    have hPF := Skeleton.StageAux.InitGeneric.planting_facts_of_hypH hst.hH
      (hst.idx (0 + 1) (by change 0 + 1 < 0 + 1 + 1; omega)).2
    have hx0 : Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 := ODE.flow_self
    have hdet1 : Mat2.det (Sset.x0.M ⟨0, by omega⟩) = 1 := hPF.det_one ⟨0, by omega⟩ le_rfl
    have hdet : Mat2.det ((Sset.virtualGrowth pd.pr pd.th Sset.tin).M ⟨0, by omega⟩) ≠ 0 := by
      rw [hx0, hdet1]; exact one_ne_zero
    have h := Skeleton.StageAux.RigidBase.norm_zeta_first hgsol (by omega) hdet hmem
    rw [hx0] at h
    exact h

end AffineCore.Leaves
