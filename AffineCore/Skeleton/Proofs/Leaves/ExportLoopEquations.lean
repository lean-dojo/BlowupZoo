/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWloop

/-!
# Exporting the loop equations

We prove `ExportLoopEquationsStatement`, the export leaf that gives the loop equations of the stages
(`LoopEquationsUpTo`) up to the landing time of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

open Set Skeleton.StageAux StageAnalysis

/-- After a generic stage has run, the loop equations of Lemma S hold up to its landing time. -/
theorem ExportLoopEquationsStatement.proof : ExportLoopEquationsStatement := by
  intro d hst hCS hC hT hSch hidxB hF
  obtain ⟨hm, lv, lo, up, hfal, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hidxB
  exact GenUpToWloop.loop_continue d hst hCS hC hT hSch hidxB hF lv lo up sel

end AffineCore.Leaves
