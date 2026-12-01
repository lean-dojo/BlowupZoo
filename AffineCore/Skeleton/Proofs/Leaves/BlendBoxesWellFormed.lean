/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF

/-!
# Well-formed blend boxes

We prove `BlendBoxesWellFormedStatement`, the stage-schema leaf saying that the blend boxes of every
generic stage are well formed: continuous observables, recovered bands strictly inside the assumed
ones, and a compact set inside the open set of the stage.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- The blend boxes of every generic stage in standing are well formed. -/
theorem BlendBoxesWellFormedStatement.proof : BlendBoxesWellFormedStatement := by
  intro d hst
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  change ((recordOf d).bBoxes d.pd d.j).WellFormed
      ((Protocol.Readout.stageSetup d.pd d.j).U d.pd.th)
  rw [hn, recordOf_bBoxes_succ, ← hn]
  exact BoxesGenericWF.blendBoxes_wellFormed d.cB d.pd d.j hst.one_le hst.thNonneg
      hst.boxFacts.insideB
    hst.boxFacts.strictB hst.boxFacts.scales

end AffineCore.Leaves
