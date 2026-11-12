/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.LemmaS.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing
import AffineCore.Skeleton.Construction.LemmaS.StepGClosedAux

/-!
# The reach of Step G along the kick family

We prove `StepGReachClosed`: at every later stage and for every kick, the amplitude of the newest
layer starts positive, equals its target `N_m^{β-1}` at the hitting time `t_a`, and `t_a` comes
before `t_in + CS / σ_{m-2}`. `StepGClosedAux.growthReachClosed_of_slots` gives it from the stage
schema leaves and slots.
-/

public section

namespace AffineCore.LemmaS
open AffineCore.Leaves AffineCore.Construction.LemmaS

/-- Along every member of the kick family of every stage `m ≥ 2`, growth reaches its target
amplitude at `t_a`, and `t_a` lies within `CS / σ_{m-2}` of the planting time. -/
theorem StepGReachClosed.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : StepGReachClosed :=
  StepGClosedAux.growthReachClosed_of_slots hGH hBF hGS hCF

end AffineCore.LemmaS
