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
# Separation of the gradient scales beyond a threshold

We prove `SchedS1Closed`. For an admissible design and `0 < εs ≤ 1/2`, beyond a threshold on `N1`
every sequence `σ` that obeys the clock law satisfies the separation facts `SchedS1`:
`σ_{j-1}³ ≤ σ_j`, `σ_{j-1} ≤ εs σ_j`, all `σ_q ≥ 1`, and the sums of the scales and of the clock
quotients are dominated by their last term. The work is in `ScheduleItemsS1.sched_S1_of`.
-/

public section

namespace AffineCore

/-- There is a threshold on `N1` beyond which the gradient scales of every admissible `k` and every
sequence obeying the clock law are separated as in `SchedS1`. -/
theorem SchedS1Closed.proof : SchedS1Closed :=
  fun W P hP εs hε hε2 ↦ Skeleton.StageAux.ScheduleItemsS1.sched_S1_of W P hP εs hε hε2

end AffineCore
