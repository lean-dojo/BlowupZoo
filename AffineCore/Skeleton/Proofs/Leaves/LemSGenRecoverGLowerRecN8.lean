/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverGPsiStanding

/-!
# Lower recovery of growth box 8: the stirring angle `ψ`

We prove `GrowthStirringAngleLowerStatement`, the stage-schema leaf for the lower edge of growth box
8 at every generic stage. The box is the stirring angle `ψ`, recovered in `(1 ± psiTolR) s*`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the stirring angle `ψ` stays at or above the lower
edge of its recovered band `(1 ± psiTolR) s*`. -/
theorem GrowthStirringAngleLowerStatement.proof : GrowthStirringAngleLowerStatement := by
  intro d hst
  unfold AtStage.RecoverGLower
  intro pd Sset hn c hc x hx hx0 hA t ht
  have hgB : ∀ j, 1 ≤ j → (recordOf d).gBoxes pd j =
      Protocol.StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG pd j)
        (BoxesGrowth.growthC d.cG pd j) := by
    intro j hj
    cases j with
    | zero => omega
    | succ n => rfl
  have hget : ∀ j, 1 ≤ j → ∀ h8 : 8 < ((recordOf d).growth pd j).length,
      ((recordOf d).growth pd j).get ⟨8, h8⟩ = BoxesGrowth.specPsi d.cG pd j := by
    intro j hj h8
    cases j with
    | zero => omega
    | succ n => rfl
  rw [hgB d.j hst.one_le] at hA
  have hw := RecoverGPsiStanding.psi_window_growth hst hc hx hx0 hA t ht
  rw [hget d.j hst.one_le hn]
  exact hw.1

end AffineCore.Leaves
