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
# The hit of Step G in box form along the kick family

We prove `GrowthHitBoxStatement`: at every later stage and for every kick, the growth phase lasts at
most `(1 + kTau εs) Λ_m/Γ_m`, it lasts at least `1/Γ_m`, and growth, blend and steer together end
before `t_in + CS / σ_{m-2}`. `GrowthPartsOfSlots.growthHitBoxClosed_of_slots` gives it from the
stage schema leaves and slots.
-/

public section

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis

/-- Along every member of the kick family of every stage `m ≥ 2`, the length of the growth phase and
of the whole stage are bounded as in the box form of the hit of Step G. -/
theorem GrowthHitBoxStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : GrowthHitBoxStatement :=
  GrowthPartsOfSlots.growthHitBoxClosed_of_slots hGH hBF hGS hCF

end AffineCore.StageAnalysis
