/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.RecoverBSlots
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactRootAux
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# The frame slot of the blend compact recovery

We prove `RbcFrameRec`, the frame bound for the compact recovery of the blend boxes at a generic
stage `j + 1`. After a recovered growth that solves the growth field and reaches the target
amplitude at `ta`, every blend solution that starts on the growth path and stays in the assumed
blend boxes has flow maps `‖M_i‖ ≤ frameK / s_i`. It follows from the letter slot `RbcLettersRec`
and the top vorticity slot `RbcOmTopRec`.
-/

public section

namespace AffineCore.Leaves

open Set Construction.StageAnalysis.RecoverBCompactRootAux Skeleton.StageAux in
/-- The frame slot of the blend compact recovery holds. Derived from `RbcLettersRec` and
`RbcOmTopRec`. -/
theorem RbcFrameRec.proof (hL : RbcLettersRec) (hO : RbcOmTopRec) : RbcFrameRec :=
  rbc_frameClause
    (fun d j hj hst ↦ by
      obtain ⟨⟨h2, h3⟩, ⟨h4, h5, h6, h7⟩⟩ := hL d j hj hst
      exact ⟨⟨hO d j hj hst, h2, h3⟩, ⟨h4, h5, h6, h7⟩, RecoverGTop.chartBudgetG_of_standing d hst⟩)

end AffineCore.Leaves
