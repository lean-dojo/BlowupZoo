/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthBoxCaps

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing

/-!
# Step G in box form along the kick family

We prove `GrowthBoxStatement`: in the growth phase of every later stage, along every member of the
kick family, the readout lies in the explicit bands recovered by the growth boxes. These are the
flat layer below, the drifts of tilt and length, two-sided bounds on `a`, `b` and `√(b/a)`, the
ratio of `Ω` to the growing mode, the logarithmic derivatives of `a` and `b`, negative amplitudes, a
decreasing relative tilt and an increasing amplitude. `GrowthBoxCaps.growthBoxClosed_of_slots`
does the work.
-/

public section

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis

/-- Step G in box form holds along every member of the kick family of every stage `m ≥ 2`, given the
stage schema leaves, the box facts and schedule slots and the facts about the letter constants. -/
theorem GrowthBoxStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : GrowthBoxStatement :=
  GrowthBoxCaps.growthBoxClosed_of_slots hGH hBF hGS hCF

end AffineCore.StageAnalysis
