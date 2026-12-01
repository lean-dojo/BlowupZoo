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
# The exact part of Step G along the kick family

We prove `GrowthExactStatement`: in the growth phase of every later stage, along every member of the
kick family, the relative tilt of the newest layer decreases, the layer below stays flat with
`ζ₀ = φ = Ω = 0`, the polar angle of the newest layer equals its relative tilt and `E1 ≥ 0`. The
proof is `GrowthPartsOfSlots.growthExactClosed_of_slots` applied to the stage schema leaves and
slots.
-/

public section

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis

/-- The exact part of Step G holds along every member of the kick family of every stage `m ≥ 2`,
given the stage schema leaves `GenHeadsRec`, the box facts and schedule slots and the facts about
the constants built from the letters. -/
theorem GrowthExactStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : GrowthExactStatement :=
  GrowthPartsOfSlots.growthExactClosed_of_slots hGH hBF hGS hCF

end AffineCore.StageAnalysis
