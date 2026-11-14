/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.CloseSchedNext

/-!
# The schedule facts of the next stage

We prove `LemSGenCloseSchedNextRec`, the close leaf giving the schedule facts `SchedFacts` of stage
`j + 1` once its clock is positive.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- At every generic stage in standing, with the close statements, the facts of Lemma S, the stage
conclusions and a positive next clock, the schedule facts of stage `j + 1` hold. -/
theorem LemSGenCloseSchedNextRec.proof : LemSGenCloseSchedNextRec := by
  intro d hst _ _ _ hcp
  exact CloseSchedNext.schedFacts_of_clockPos hst hcp

end AffineCore.Leaves
