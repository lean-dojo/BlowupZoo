/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Standing
import AffineCore.Skeleton.Framework.StageAux.GenDict

/-!
# The schedule slot

We prove `GenSchedSlotRec`: at a stage `n` in pre-standing the schedule facts hold at every stage
`m ≤ n` and the start time of stage `n + 1` is later than that of stage `n`.
-/

public section

namespace AffineCore.Leaves

/-- Every stage in pre-standing has the schedule facts up to it and a later next planting time. -/
theorem GenSchedSlotRec.proof : GenSchedSlotRec :=
  Skeleton.StageAux.GenDict.genSchedSlot_of_pre

end AffineCore.Leaves
