/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Framework.StageAux.GenStandingOf

/-!
# The kick range of a later stage

The kick range `[0, λ_max]` of stage `n + 1` in the protocol readout is the range of its stage
setup. `lam_mem_setup` converts membership between the two, for the `_of_preStanding` wrappers of
Step B.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.StepHeadsAux

open AffineCore.Protocol AffineCore.Protocol.StageSetup
open AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric


/-- A kick in `[0, λ_max]` of the readout at stage `n + 1` is in the kick range of the stage
setup. -/
theorem lam_mem_setup {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    {lam : ℝ} (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1))) :
    lam ∈ Icc 0 (setupAt (protocolData W.CS P N1 k) n).inp.lamMax := by
  rwa [ReadoutDict.readout_lamMax_succ] at hlam

end AffineCore.Construction.StageAnalysis.StepHeadsAux
