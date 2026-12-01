/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.InitBlendSteer
import AffineCore.Framework.ODE.Hitting

/-!
# The steer starts in its recovered bands

We prove `SteerInitStatement`, the stage-schema leaf saying that at every generic stage the state at
the end `t₁` of the blend lies in the recovered bands of the steer boxes.
-/

public section

open Set

namespace AffineCore.Leaves

/-- At every generic stage, given recovered growth and blend runs, the state at `t₁` lies in the
recovered steer bands. -/
theorem SteerInitStatement.proof : SteerInitStatement := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst
    unfold AtStage.InitS
    intro pd Sset hG _ _ _ _ hB
    have hcB := Skeleton.StageAux.InitBlendSteer.InitBCompatible.of_facts hst.initBS
    have hcS := Skeleton.StageAux.InitBlendSteer.InitSCompatible.of_facts hst.initBS
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hmem : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem hcB.tin_le_thor
    exact Skeleton.StageAux.InitBlendSteer.initS_lists cG cB cS pd hcS (hG _ hmem)
      (hB _ ⟨hcS.ta_le_t1, le_rfl⟩)

end AffineCore.Leaves
