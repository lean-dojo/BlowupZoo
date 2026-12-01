/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate

/-!
# Well-formed growth boxes

We prove `GrowthBoxesWellFormedStatement`, the stage-schema leaf saying that the growth boxes of
every generic stage are well formed.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- The growth boxes of every generic stage in standing are well formed. -/
theorem GrowthBoxesWellFormedStatement.proof : GrowthBoxesWellFormedStatement := by
  intro d hst
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  change ((recordOf d).gBoxes d.pd d.j).WellFormed
      ((Protocol.Readout.stageSetup d.pd d.j).U d.pd.th)
  rw [hn, recordOf_gBoxes_succ, ← hn]
  have hdet : d.pd.th.detLo < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  exact BoxesGrowth.growthBoxes_wellFormed_of_standing hst d.cG hst.hcG.strict hst.thNonneg hdet
    hst.growthFacts.thLenLo_lt hst.growthFacts.thZ2Lo_lt

end AffineCore.Leaves
