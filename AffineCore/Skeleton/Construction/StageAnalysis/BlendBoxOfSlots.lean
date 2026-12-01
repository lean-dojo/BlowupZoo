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
public import AffineCore.Skeleton.Leaves.SlotsRec
import AffineCore.Skeleton.Construction.StageAnalysis.BlendBox

/-!
# Step B in box form under the standing slots

We wrap `AffineCore.Construction.StageAnalysis.BlendBox` for `BlendBoxStatement.proof`.
`blendBox_of_preStanding` builds the leaf datum of stage `n + 1` from the pre-standing hypotheses
and the slots (heads, box facts, schedule, constants, tracking letters), and concludes Step B in box
form along every member of the kick family.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendBoxOfSlots

open AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol
open AffineCore.Skeleton AffineCore.Skeleton.StageAux
open AffineCore.Skeleton.StageAux.GenStandingOf AffineCore.Construction.StageAnalysis

/-- Step B in box form at stage `n + 1`, along every member of the kick family with `λ ∈ [0, λ_max]`
and up to every time `t'`, from the pre-standing hypotheses and the leaf slots. -/
theorem blendBox_of_preStanding (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot) (hCF : ConstsFactsOfLetters) (hTL : TrackLettersRec) {W : StageWindows}
    {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)), ∀ t' : ℝ,
      BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH (genLeafData W L P ε εs N1 k n) hst
  intro lam hlam t'
  have hl := StepHeadsAux.lam_mem_setup hlam
  exact BlendBox.blendBox_of_conclusions (genLeafData W L P ε εs N1 k n) hst hC (hTL _ hst)
    lam hl t'

end AffineCore.Construction.StageAnalysis.BlendBoxOfSlots
