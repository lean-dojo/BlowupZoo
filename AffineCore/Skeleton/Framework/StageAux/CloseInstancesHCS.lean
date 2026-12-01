/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.CloseInstances

/-!
# The lower instances from the closed statements

We build `StepRows` from the bundle `CloseStatements` and restate `famAt_top`, `lowerAt_top` and
`lowerAt_below` with the step rows taken from it.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseInstances

open Leaves StageAnalysis

/-- The step rows from the closed statements. -/
private theorem stepRows_of (hCS : CloseStatements) : StepRows where
  stepG := hCS.stepG
  stepB := hCS.stepB
  stepGexact := hCS.growthExact
  stepGbox := hCS.growthBox
  stepGhitbox := hCS.growthHitBox
  stepGreach := hCS.growthReach
  stepGtop := hCS.growthTopPair
  stepBbox := hCS.blendBox
  stepBgain := hCS.blendGain
  stepBtopPair := hCS.blendTopPair
  stepS := hCS.stepS
  oldStrain_a := hCS.oldStrain_a
  oldStrain_b := hCS.oldStrain_b
  oldStrain_c := hCS.oldStrain_c
  oldStrain_d := hCS.oldStrain_d
  steerReduction := hCS.reduction
  model := hCS.model
  signs := hCS.signs

/-- `FamAt` at the top stage from the closed statements. -/
theorem famAt_top' (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) (hCS : CloseStatements) : FamAt d (d.j + 1) :=
  famAt_top d hst hC (stepRows_of hCS)

/-- `LowerAt` at the top stage from the closed statements. -/
theorem lowerAt_top' (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) (hCS : CloseStatements) : LowerAt d (d.j + 1) :=
  lowerAt_top d hst hC (stepRows_of hCS) hCS.closure

/-- `LowerAt` at every stage `2 ≤ m ≤ j` from the closed statements. -/
theorem lowerAt_below' (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    {m : ℕ} (hm : 2 ≤ m)
    (hmj : m ≤ d.j) : LowerAt d m :=
  lowerAt_below d hst (stepRows_of hCS) hCS.closure hm hmj

end CloseInstances
end StageAux
end Skeleton
end AffineCore
