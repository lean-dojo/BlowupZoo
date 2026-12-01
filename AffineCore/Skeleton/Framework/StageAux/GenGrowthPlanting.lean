/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsClosed
public import AffineCore.Skeleton.Framework.StageAux.GenGrowthSlots

/-!
# The growth planting slot from its parts

`growthPlantingSlot_of` closes `GenGrowthSlots.GrowthPlantingSlot` from the sub-standing facts and a
residual, which here is empty (`GrowthPlantResidual`, `growthPlantResidual_trivial`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenGrowthPlanting

open Protocol Leaves StageAnalysis GrowthAdequate GrowthPlanting BoxesGrowth

/-- The residual hypothesis of the growth planting slot, with no fields. -/
structure GrowthPlantResidual (d : LeafData) : Prop where

/-- The empty residual holds. -/
theorem growthPlantResidual_trivial (d : LeafData) : GrowthPlantResidual d := ⟨⟩

/-- The growth planting slot from the sub-standing facts at every stage in pre-standing and the
residual. -/
theorem growthPlantingSlot_of
    (hSub : ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
      (k : ℕ → ℕ) (n : ℕ),
      GenSlots.GenPreStanding W L P ε εs N1 k n →
      SubStanding (GenStandingOf.genLeafData W L P ε εs N1 k n))
    (hRes : ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
      (k : ℕ → ℕ) (n : ℕ),
      GenSlots.GenPreStanding W L P ε εs N1 k n →
        GrowthPlantResidual (GenStandingOf.genLeafData W L P ε εs N1 k n)) :
    GenGrowthSlots.GrowthPlantingSlot := by
  intro W L P ε εs N1 k n s
  have _r := hRes W L P ε εs N1 k n s
  have hsub := hSub W L P ε εs N1 k n s
  exact ⟨GrowthSlotsClosed.growthFactsB_closed2 hsub,
    GrowthSlotsClosed.initBSFactsB_closed2 hsub,
    GrowthSlotsClosed.steerPampFactsB_closed2 hsub,
    GrowthSlotsClosed.hitsGapB_closed2 hsub,
    GrowthSlotsClosed.steerDataFactsB_closed2 hsub,
    GrowthSlotsClosed.us0Facts_closed2 hsub⟩

end GenGrowthPlanting
end StageAux
end Skeleton
end AffineCore
