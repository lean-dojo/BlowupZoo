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
import AffineCore.Skeleton.Proofs.SchedS1Closed
import AffineCore.Skeleton.Proofs.SchedS3Closed
import AffineCore.Skeleton.Proofs.SchedS5Closed

/-!
# Geometric growth of the rates beyond a threshold

We prove `SchedS10Closed` with the threshold forms of `SchedS1`, `SchedS3` and `SchedS5`. Beyond a
threshold on `N1`, the rates satisfy `Γ_j ≤ εs Γ_{j+1}` and `X_j ≤ εs X_{j+1}`, they are positive,
and their partial sums are dominated by the last term. The threshold is the largest of the four
thresholds involved.
-/

public section

namespace AffineCore

/-- The rates `Γ_j` and steered rates `X_j` grow geometrically beyond a threshold on `N1`. -/
theorem SchedS10Closed.proof : SchedS10Closed := by
  intro W hW P hP εs hε hε2
  obtain ⟨T0, hT0⟩ := Skeleton.StageAux.ScheduleItemsS1.sched_S10_of W P hP εs hε hε2
  obtain ⟨T1, hT1⟩ := SchedS1Closed.proof W P hP εs hε hε2
  obtain ⟨T3, hT3⟩ := SchedS3Closed.proof W hW P hP εs hε hε2
  obtain ⟨T5, hT5⟩ := SchedS5Closed.proof W P hP εs hε hε2
  refine ⟨max T0 (max T1 (max T3 T5)), fun N1 hN k hk sig m hclk ↦ ?_⟩
  have e0 : T0 ≤ N1 := (le_max_left _ _).trans hN
  have e1 : T1 ≤ N1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have e3 : T3 ≤ N1 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have e5 : T5 ≤ N1 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  exact hT0 N1 e0 k hk sig m hclk (hT1 N1 e1 k hk sig m hclk) (hT3 N1 e3 k hk sig m hclk)
    (hT5 N1 e5 k hk sig m hclk)

end AffineCore
