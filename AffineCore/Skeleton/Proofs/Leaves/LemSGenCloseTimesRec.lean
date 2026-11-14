/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.CloseStep
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
import AffineCore.Skeleton.Framework.StageAux.CloseTimesLetters
import AffineCore.Skeleton.Framework.StageAux.RampDoneStanding
import AffineCore.Skeleton.Framework.StageAux.CloseClockPos
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseTinLeRec

/-!
# The time facts of the stage just run

We prove `LemSGenCloseTimesRec`, the close leaf giving `CloseStep.TimesFacts` at readout stage
`m = j + 1`, the stage just run: its times are ordered, `tIn < tA < tOne < tB = tIn (m + 1)`, its
length is at most `lenStage / σ_{m-2}`, the ramp time `1/Γ` fits before `tA`, and `σ_m > 0`.
-/

public section

open Set

namespace AffineCore.Leaves

/-- At every generic stage in standing, under the close statements, with the facts of Lemma S up to
the start `tIn (j + 1)` of the stage and the stage conclusions, the time facts of readout stage
`j + 1` hold. -/
theorem LemSGenCloseTimesRec.proof : LemSGenCloseTimesRec := by
  intro d hst _ _ hC
  have hj := hst.one_le
  have hpos := Leaves.LemSGenCloseTinLeRec.lengths_pos d hst
  have hσ := (Skeleton.StageAux.CloseClockPos.clockPos_of_standing d hst hC).1
  have hramp := Skeleton.StageAux.RampDoneStanding.ramp_done_of_standing d hst hst.hitsGap hC
  have hlen := Skeleton.StageAux.CloseTimesLetters.windows_le_lenStage hst hst.growthFacts.stageLen
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by simp only at hj; omega⟩
    exact
      { times_new := Skeleton.StageAux.CloseTimes.times_new_of_conclusions W P N1 k (m := n + 1 + 1)
          (by omega) hC hpos.1 hpos.2
        stage_len_new := Skeleton.StageAux.CloseTimes.stage_len_new W P N1 k (m := n + 1 + 1)
            (by omega) hC hlen
        ramp_done_new := hramp
        sigma_pos_new := hσ }

end AffineCore.Leaves
