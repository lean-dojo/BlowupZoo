/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt

/-!
# The growth reaches its target

We prove `GrowthHitsTargetStatement`, the stage-schema leaf saying that at every generic stage,
along the growth run in its recovered bands, the amplitude `-Θ` starts below the target, reaches it
by `t_in + taMax`, and increases strictly.
-/

public section

open Set

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- At every generic stage the growth amplitude is below the target at `t_in`, reaches it by `t_in +
taMax` and is strictly increasing on the horizon. -/
theorem GrowthHitsTargetStatement.proof : GrowthHitsTargetStatement := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst
    have hf := hst.hitsGap
    have hG := hst.growthFacts
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨ n, rfl ⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hidx := (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hPF := InitGeneric.planting_facts_of_hypH hst.hH hidx
    have hnum := hf.floor_num_pos
    have hgap := hf.gap
    exact HitsStanding.hits_of_standing_boxes _ hst hf.aPrevR_le_one hf.rLoR_pos
      hG.nlay_pos hf.vthTopLo_nonneg hf.vthTopHi_le hf.sig_pos hnum hf.chiHiR_pos hf.ustar0_pos
      (fun t ht ↦ PlantingSlopeAt.ramp_parent_eq_one_of_le hst.hH hst.hP ht.1)
      hPF.top_Theta hPF.top_Omega hG.seed_neg hG.seed_lt_target hG.tilt_letters
        hG.taMax_nonneg hG.taMax_fit
      hgap

end AffineCore.Leaves
