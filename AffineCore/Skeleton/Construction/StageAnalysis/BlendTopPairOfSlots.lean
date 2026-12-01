/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.Step

public import AffineCore.Skeleton.Construction.StageAnalysis.StepHeadsAux
import AffineCore.Skeleton.Construction.StageAnalysis.BlendTopPairOfConclusions

/-!
# The top pair of Step B under the standing slots

We wrap `AffineCore.Construction.StageAnalysis.BlendTopPairOfConclusions` for
`BlendTopPairStatement.proof`: the top-pair clause of Step B at stage `n + 1` along every member of
the kick family, from the pre-standing hypotheses and the slots.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendTopPairOfSlots

open AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol
open AffineCore.Skeleton AffineCore.Skeleton.StageAux
open AffineCore.Skeleton.StageAux.GenStandingOf AffineCore.Construction.StageAnalysis.StepHeadsAux

/-- The top pair of Step B at stage `n + 1` along every member of the kick family with
`λ ∈ [0, λ_max]` and up to every time `t'`. -/
theorem blendTopPair_of_preStanding (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot) (hCF : ConstsFactsOfLetters) {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)), ∀ t' : ℝ,
      BlendTopPair W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH (genLeafData W L P ε εs N1 k n) hst
  intro lam hlam t'
  exact BlendTopPairOfConclusions.blendTopPair_of_conclusions
      (genLeafData W L P ε εs N1 k n) hst hC lam
    (lam_mem_setup hlam) t'

end AffineCore.Construction.StageAnalysis.BlendTopPairOfSlots
