/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthBox

/-!
# Step G in box form, closed

We discharge the rate-cap domination of `AffineCore.Construction.StageAnalysis.GrowthBox` and close
Step G in box form (`StageAnalysis.GrowthBoxStatement`) from the leaf slots.
-/

public section

noncomputable section

namespace AffineCore.Construction.StageAnalysis.GrowthBoxCaps

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves

/-- The rate caps of the growth coefficients dominate, for every datum in standing. -/
theorem rateCapsDom_of : GrowthBox.RateCapsDom := fun d hst ↦
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  ⟨RecoverGTop.raG_le_kLogCoef d hst hv, RecoverGTop.rbG_le_kLogCoef d hst hv,
    RecoverGTop.raG_add_rbG_le d hst hv,
    fun h1 ↦ ⟨RecoverGTop.raG_eq_zero_of_j_lt_two d (by omega),
      RecoverGTop.rbG_eq_zero_of_j_lt_two d (by omega)⟩⟩

/-- Step G in box form along every member of the kick family, from the heads, box facts, schedule
and constants slots. -/
theorem growthBoxClosed_of_slots (hGH : GenHeads recordOf) (hBF : GenStandingOf.BoxFactsSlot)
    (hGS : GenStandingOf.GenSchedSlot)
    (hCF : ConstsFactsOfLetters) : AffineCore.StageAnalysis.GrowthBoxStatement :=
  GrowthBox.growthBoxClosed_of_rateCaps hGH hBF hGS hCF rateCapsDom_of

end AffineCore.Construction.StageAnalysis.GrowthBoxCaps
