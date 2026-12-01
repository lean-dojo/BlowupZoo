/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1
import AffineCore.Skeleton.Framework.StageAux.Stage1Slots
import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage2Letters
import AffineCore.Skeleton.Framework.StageAux.Stage2Slots

/-!
# Proposition 4.6

We prove `FirstStageFrameStatement`: under the standing hypotheses, when the first stage has no
default, Proposition 4.6 holds for the protocol readout on `[t_in(1), t_a(2)]`.
-/

public section

namespace AffineCore.StageAnalysis

/-- Proposition 4.6 holds for the protocol readout on `[t_in(1), t_a(2)]`. -/
theorem FirstStageFrameStatement.proof : FirstStageFrameStatement :=
  Skeleton.StageAux.Stage1Closed.firstStageFrameStatement_of_slots
    (Skeleton.StageAux.Stage1Slots.conclusionsSlot_of
      Skeleton.StageAux.Stage2Slots.secondStageTimesSlot_of_standing)
    (Skeleton.StageAux.Stage1Slots.secondStageFrameHyp_of_slots
      Skeleton.StageAux.Stage2Slots.secondStageExistsSlot_of_standing
      Skeleton.StageAux.Stage2Slots.secondStageTimesSlot_of_standing)

end AffineCore.StageAnalysis
