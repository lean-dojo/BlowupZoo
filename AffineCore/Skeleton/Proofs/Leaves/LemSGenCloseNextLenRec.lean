/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.IndexAt
import AffineCore.Skeleton.Framework.StageAux.IndexAtTB

/-!
# The next stage has positive length

We prove `LemSGenCloseNextLenRec`, the close leaf giving `t_in(j + 1) < t_in(j + 2)`: each new stage
starts strictly after the previous one.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- At every generic stage in standing, with the close statements, the facts of Lemma S, the stage
conclusions and the schedule facts of stage `j + 1`, the planting time of stage `j + 2` is later
than that of stage `j + 1`. -/
theorem LemSGenCloseNextLenRec.proof : LemSGenCloseNextLenRec := by
  intro d hst _ _ _ hS
  exact IndexAt.tIn_lt_tIn_succ_of_sched d.W d.P d.N1 d.k (d.j + 1) hS.Gam_pos hS.Lam_pos
    (IndexAtTB.horizon_next_nonneg d hst)

end AffineCore.Leaves
