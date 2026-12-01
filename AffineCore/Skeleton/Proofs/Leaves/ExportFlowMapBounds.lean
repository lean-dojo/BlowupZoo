/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWf
import AffineCore.Skeleton.Framework.StageAux.StepHviiiTop

/-!
# Exporting clause (f) of Lemma S

We prove `ExportFlowMapBoundsStatement`, the export leaf that gives clause (f) of Lemma S, the flow
maps and their bounds, up to the landing time of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

/-- After a generic stage has run, clause (f) of Lemma S holds up to its landing time. -/
theorem ExportFlowMapBoundsStatement.proof : ExportFlowMapBoundsStatement :=
  fun d hst hS hC hT hSn hidxB hF ↦
  Skeleton.StageAux.GenUpToWf.f_continue hst.hH hT.times_new hst.hschedF
    ⟨by rw [hst.hCdef]; rfl, by rw [hst.hCdef]; rfl⟩
    (Skeleton.StageAux.StepHviiiTop.holdFrames_top_of_upTo d hst hC hidxB hS hSn hF).2
    hF.f

end AffineCore.Leaves
