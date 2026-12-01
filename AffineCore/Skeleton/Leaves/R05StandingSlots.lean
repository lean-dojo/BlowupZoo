/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenGrowthPlanting

/-!
# Standing slots of Lemma S

The propositions that build the generic standing of a stage from its pre-standing: the side facts
of the boxes, the growth planting facts and the residual of the growth planting.
-/

public section

namespace AffineCore
namespace Leaves

open StageAnalysis

/-- The slot `BoxSideSlot`: every datum in pre-standing has the side facts of its boxes. -/
@[expose] def BoxSideSlotRec : Prop := Skeleton.StageAux.GenBoxSlots.BoxSideSlot

/-- The slot `GrowthPlantingSlot`: every datum in pre-standing has the growth facts of the planted
layer. -/
@[expose] def GrowthPlantingSlotRec : Prop := Skeleton.StageAux.GenGrowthSlots.GrowthPlantingSlot

/-- For every datum in pre-standing, the residual facts `GrowthPlantResidual` of the growth planting
hold for its leaf datum `genLeafData`. -/
@[expose] def GrowthPlantResidualRec : Prop :=
  ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ),
    Skeleton.StageAux.GenSlots.GenPreStanding W L P ε εs N1 k n →
      Skeleton.StageAux.GenGrowthPlanting.GrowthPlantResidual
        (Skeleton.StageAux.GenStandingOf.genLeafData W L P ε εs N1 k n)

end Leaves
end AffineCore
