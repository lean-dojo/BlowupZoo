/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToAll
import AffineCore.Skeleton.Framework.StageAux.Stage1Slots
import AffineCore.Skeleton.Framework.StageAux.Stage2Slots
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToLoop

/-!
# The base of the induction of Lemma S

We prove `InductionBase`: under the standing hypotheses the first stage has no default, the
induction hypothesis (H) holds at stage two and the facts of Lemma S hold up to `t_in(2)`.
-/

public section

namespace AffineCore.StageAnalysis

/-- The base of the induction of Lemma S holds. -/
theorem InductionBase.proof : InductionBase :=
  Skeleton.StageAux.Stage1UpToAll.inductionBase_of_slots
    (Skeleton.StageAux.Stage1Slots.conclusionsSlot_of
      Skeleton.StageAux.Stage2Slots.secondStageTimesSlot_of_standing)
    (fun _ _ _ _ _ _ hD hSE ↦ le_trans hSE.epss_le_one hD.one_le_kClock)
    (fun _ _ _ _ _ _ _ s ↦ Skeleton.StageAux.Stage1UpToLoop.loop_upTo_two_of_standing s)

end AffineCore.StageAnalysis
