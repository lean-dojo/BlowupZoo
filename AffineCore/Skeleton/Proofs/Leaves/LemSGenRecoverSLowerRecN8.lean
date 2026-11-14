/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWLetters

/-!
# Lower recovery of steer box 8: the normalised vorticity `W`

We prove `SteerPrevNormVorticityLowerStatement`, the stage-schema leaf for the lower edge of steer
box 8 at every generic stage. The box is the normalised vorticity `W = Ω_prev / σ_{j-1}` of the
previous layer, recovered in `[wLoR, wHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the normalised vorticity `W = Ω_prev / σ_{j-1}` of the previous layer stays at or
above the lower edge of its recovered band `[wLoR, wHiR]`. -/
theorem SteerPrevNormVorticityLowerStatement.proof : SteerPrevNormVorticityLowerStatement :=
  RecoverSChiWGlue.steerPrevNormVorticityLowerStatement_of_budget
    (fun d hst hP _ ↦
      RecoverSChiWGlue.chiWBudgetOfLetterFacts d hst
        (RecoverSChiWLetters.chiWLetterFacts_of_standing d hst hP))

end AffineCore.Leaves
