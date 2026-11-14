/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS3

/-!
# The rate identities beyond a threshold

We prove `SchedS9Closed`. For valid windows, an admissible design and `0 < εs ≤ 1/2`, beyond a
threshold on `N1` the tilts, rates and tilt amplitudes along any sequence obeying the clock law
satisfy `s_j σ_{j-1} = L_j σ_{j-2}`, `(1 - εs) L_j σ_{j-2} ≤ Γ_j ≤ L_j σ_{j-2}`, the matching bounds
for `X_j = L_j Γ_j`, and `ϖ_j = L_j s_j`. The proof combines `sched_S3_of` with `sched_S9_of` beyond
the larger of their thresholds.
-/

public section

noncomputable section

namespace AffineCore

open Skeleton.StageAux.ScheduleItemsS3

/-- Beyond a threshold on `N1`, the identities and two-sided bounds `SchedS9` between tilts, rates
and tilt amplitudes hold at every stage. The tilt facts `SchedS3` feed them. -/
theorem SchedS9Closed.proof : SchedS9Closed := by
  intro W hW P hP εs hε hε2
  obtain ⟨a, ha⟩ := sched_S3_of W hW P hP εs hε hε2
  obtain ⟨b, hb⟩ := sched_S9_of W hW P hP εs hε hε2
  exact ⟨max a b, fun N1 hN1 k hk sig m hclk ↦
    hb N1 ((le_max_right a b).trans hN1) k hk sig m hclk
      (ha N1 ((le_max_left a b).trans hN1) k hk sig m hclk)⟩

end AffineCore
