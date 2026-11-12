/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1

/-!
# Clock quotients against the tilt amplitudes beyond a threshold

We prove `SchedS13Closed`. Beyond a threshold on `N1`, from stage `2` on the tilt amplitude
satisfies `ϖ_j σ_{j-1} = L_j² σ_{j-2}`, and every clock quotient `σ_p / σ_{j-1}` with `p + 2 ≤ j` is
at most `εs ϖ_j`. The proof feeds the separation facts `SchedS1` to `ScheduleItemsS1.sched_S13_of`.
-/

public section

namespace AffineCore

/-- Beyond a threshold on `N1`, the identity and the clock quotient bounds of `sched_S13` hold at
every stage for every admissible `k` and every sequence obeying the clock law. -/
theorem SchedS13Closed.proof : SchedS13Closed := by
  intro W hW P hP εs hε hε2
  obtain ⟨N₁, h₁⟩ := Skeleton.StageAux.ScheduleItemsS1.sched_S1_of W P hP εs hε hε2
  obtain ⟨N₂, h₂⟩ := Skeleton.StageAux.ScheduleItemsS1.sched_S13_of W P εs hε hε2
  refine ⟨max N₁ N₂, fun N1 hN1 k hk sig m hclk ↦ ?_⟩
  exact h₂ N1 ((le_max_right _ _).trans hN1) k hk sig m hclk
    (h₁ N1 ((le_max_left _ _).trans hN1) k hk sig m hclk)

end AffineCore
