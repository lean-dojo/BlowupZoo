/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactRootAux
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Compact recovery of the blend boxes

We prove `BlendCompactStatement`, the stage-schema leaf that keeps every blend-phase solution of
a generic stage inside the compact set `blendC` of its boxes while it stays in the assumed bands.
The bounds on the letters and on the top vorticity come in as the slot leaves `RbcLettersRec` and
`RbcOmTopRec`.
-/

public section

namespace AffineCore.Leaves

open Set Construction.StageAnalysis.RecoverBCompactRootAux Skeleton.StageAux in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, every blend-phase solution from that state that stays in the assumed blend bands up to `c ≤
t₁` stays in the compact set of the blend boxes. Derived from `RbcLettersRec` and `RbcOmTopRec`
(the frame slot `RbcFrameRec` is not used). -/
theorem BlendCompactStatement.proof (hL : RbcLettersRec) (hO : RbcOmTopRec)
    (_hF : RbcFrameRec) : BlendCompactStatement :=
  rbc_root
    (fun d j hj hst ↦ by
      obtain ⟨⟨h2, h3⟩, ⟨h4, h5, h6, h7⟩⟩ := hL d j hj hst
      exact ⟨⟨hO d j hj hst, h2, h3⟩, ⟨h4, h5, h6, h7⟩, RecoverGTop.chartBudgetG_of_standing d hst⟩)

end AffineCore.Leaves
