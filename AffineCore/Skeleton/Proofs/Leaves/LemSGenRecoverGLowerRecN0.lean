/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

/-!
# Lower recovery of growth box 0: the tilt of the previous layer

We prove `GrowthPrevTiltLowerStatement`, the stage-schema leaf for the lower edge of growth box 0 at
every generic stage. The box is the tilt of the previous layer, recovered in `±phiPrevR ϖ`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace GrowthPrevTiltLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol Protocol.StageSetup

/-- Along the growth curve from the planted start, the previous-layer tilt and vorticity both stay
  at zero, so they sit inside both of their growth bounds. -/
theorem phiPrev_omPrev_bounds_of_standing (d : LeafData) (hst : GenStanding d) {j : ℕ}
    (hj : d.j = j + 1)
    {c : ℝ} {x : ℝ → StageState (j + 1 + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd (j + 1)).P)
      ((Readout.stageSetup d.pd (j + 1)).U d.pd.th) (Readout.stageSetup d.pd (j + 1)).tin c x)
    (hx0 : x (Readout.stageSetup d.pd (j + 1)).tin = (Readout.stageSetup d.pd (j + 1)).x0) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd (j + 1)).tin c,
      ((specPhiPrev d.cG d.pd (j + 1)).lo' ≤ (specPhiPrev d.cG d.pd (j + 1)).f (x t) ∧
        (specPhiPrev d.cG d.pd (j + 1)).f (x t) ≤ (specPhiPrev d.cG d.pd (j + 1)).hi') ∧
      ((specOmPrev d.cG d.pd (j + 1)).lo' ≤ (specOmPrev d.cG d.pd (j + 1)).f (x t) ∧
        (specOmPrev d.cG d.pd (j + 1)).f (x t) ≤ (specOmPrev d.cG d.pd (j + 1)).hi') := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain rfl : jj = j + 1 := hj
  dsimp only [LeafData.pd] at hx hx0 ⊢
  have hth := hst.thNonneg
  have hdet : ∀ s ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).tin c,
      Mat2.det ((x s).M ⟨j + 1 - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth.det ((hx.mem s hs) ⟨j + 1 - 1, by omega⟩).1)
  have hζ2 : ∀ s ∈ Ioo (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).tin c,
      Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P (x s)
        ⟨j + 1 - 1, by omega⟩ 1 ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth.z2
      (((hx.mem s (Ioo_subset_Icc_self hs)) ⟨j + 1 - 1, by omega⟩).2.2 (by simp)))
  have hpf := InitGeneric.planting_facts_of_hypH (n := j) hst.hH
    (RecoverGParent.idx_at_tIn _ hst)
  have hidx : (⟨j + 1 - 1, by omega⟩ : Fin (j + 1 + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp)
  have h1 : Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P
      (x (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).tin)
        ⟨j + 1 - 1, by omega⟩ 0 = 0 := by
    rw [hx0, hidx]; exact hpf.land_zeta1
  have h2 : (x (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).tin).Omega
      ⟨j + 1 - 1, by omega⟩ = 0 := by
    rw [hx0, hidx]; exact hpf.land_Omega
  intro t ht
  have hφ : (specPhiPrev cG (protocolData W.CS P N1 k) (j + 1)).f (x t) = 0 :=
    GrowthExact.tiltChart_prev_eq_zero hx (by omega) hdet hζ2 h1 t ht
  have hΩ : (specOmPrev cG (protocolData W.CS P N1 k) (j + 1)).f (x t) = 0 :=
    GrowthExact.Omega_prev_eq_zero hx (by omega) hdet hζ2 h1 h2 t ht
  have hR := hst.hcG
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change -(cG.box.phiPrevR * _) ≤ _
    rw [hφ, hR.phiPrevR_zero, zero_mul]
    simp
  · change _ ≤ cG.box.phiPrevR * _
    rw [hφ, hR.phiPrevR_zero, zero_mul]
  · change -(cG.box.OmPrevLoR * _) ≤ _
    rw [hΩ, hR.OmPrevLoR_zero, zero_mul]
    simp
  · change _ ≤ cG.box.OmPrevHiR * _
    rw [hΩ, hR.OmPrevHiR_zero, zero_mul]

end GrowthPrevTiltLowerStatement

open Leaves.GrowthPrevTiltLowerStatement in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the tilt of the previous layer stays at or above the
lower edge of its recovered band `±phiPrevR ϖ`. -/
theorem GrowthPrevTiltLowerStatement.proof : GrowthPrevTiltLowerStatement := by
  intro d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd]
  intro _ c _ x hx hx0 _ t ht
  exact (phiPrev_omPrev_bounds_of_standing _ hst rfl hx hx0 t ht).1.1

end Leaves
end AffineCore
