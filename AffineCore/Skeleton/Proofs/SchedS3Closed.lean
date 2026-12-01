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
# Smallness of the tilts beyond a threshold

We prove `SchedS3Closed`. For valid windows, an admissible design and `0 < εs ≤ 1/2`, beyond a
threshold on `N1` the tilts `s_j` and tilt amplitudes `ϖ_j = L_j s_j` computed along any sequence
obeying the clock law are at most `εs` and small against `s_*`, and the log gains satisfy
`L_l ≤ Q_l log N_l` and `L_l ≤ (log N_l)²`. The work is in `ScheduleItemsS3.sched_S3_of`.
-/

public section

noncomputable section

namespace AffineCore

open Skeleton.StageAux.ScheduleItemsS3

/-- Beyond a threshold on `N1`, the tilt and log gain facts `SchedS3` hold at every stage for every
admissible `k` and every sequence of gradient scales obeying the clock law. -/
theorem SchedS3Closed.proof : SchedS3Closed :=
  fun W hW P hP εs hε hε2 ↦ sched_S3_of W hW P hP εs hε hε2

end AffineCore
