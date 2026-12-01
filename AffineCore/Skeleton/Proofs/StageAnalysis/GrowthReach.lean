/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthPartsOfSlots

/-!
# The reach of Step G along the kick family

We prove `GrowthReachStatement`: at every later stage and for every kick, the amplitude of the
newest layer starts positive, equals its target `N_m^{β-1}` at the hitting time `t_a`, and `t_a`
comes before `t_in + CS / σ_{m-2}`. `GrowthPartsOfSlots.growthReachClosed_of_slots` gives it from
the stage schema leaves and slots.
-/

public section

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis

/-- Along every member of the kick family of every stage `m ≥ 2`, growth reaches its target
amplitude at `t_a`, and `t_a` lies within `CS / σ_{m-2}` of the planting time. -/
theorem GrowthReachStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : GrowthReachStatement :=
  GrowthPartsOfSlots.growthReachClosed_of_slots hGH hBF hGS hCF

end AffineCore.StageAnalysis
