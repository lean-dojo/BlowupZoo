/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN0

/-!
# Lower recovery of growth box 3: the vorticity `Ω` of the previous layer

We prove `GrowthPrevVorticityLowerStatement`, the stage-schema leaf for the lower edge of growth box
3 at every generic stage. The box is the vorticity `Ω` of the previous layer, recovered in
`[-OmPrevLoR σ, OmPrevHiR σ]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves

open Leaves.GrowthPrevTiltLowerStatement in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the vorticity `Ω` of the previous layer stays at or
above the lower edge of its recovered band `[-OmPrevLoR σ, OmPrevHiR σ]`. -/
theorem GrowthPrevVorticityLowerStatement.proof : GrowthPrevVorticityLowerStatement := by
  intro d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd]
  intro _ c _ x hx hx0 _ t ht
  exact (phiPrev_omPrev_bounds_of_standing _ hst rfl hx hx0 t ht).2.1

end Leaves
end AffineCore
