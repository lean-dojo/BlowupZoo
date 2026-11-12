/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Lower recovery of growth box 5: the drift of `ρ` of the previous layer

We prove `GrowthPrevLogLengthDriftLowerStatement`, the stage-schema leaf for the lower edge of
growth box 5 at every generic stage. The box is the drift of `ρ = log ‖ζ‖` of the previous layer
from its planted value, recovered in `[rhoDriftLoR s_{j-1}, rhoDriftHiR s_{j-1}]` with `s_{j-1}` the
tilt of that layer. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.RecoverGParent Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the drift of `ρ = log ‖ζ‖` of the previous layer from
its planted value stays at or above the lower edge of its recovered band
`[rhoDriftLoR s_{j-1}, rhoDriftHiR s_{j-1}]`, with `s_{j-1}` the tilt of that layer. -/
theorem GrowthPrevLogLengthDriftLowerStatement.proof : GrowthPrevLogLengthDriftLowerStatement := by
  intro d hst
  have hj := hst.one_le
  have hcb : ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hfloor := hst.growthFacts.rhoDrift_lo
  have hOm := hst.hcG.b1_OmOldLoA_nonneg
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hj; simp at this; omega⟩
  dsimp only [AtStage.RecoverGLower, LeafData.pd] at hfloor ⊢
  intro hn c _ x hx hx0 hIn t ht
  have hmono := rhoPrev_monotone_of _ hst hcb hOm ⟨hx, hx0, hIn⟩
  have h0 : Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P
      (x (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).tin) (prevIdx (j + 1)) ≤
      Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P (x t)
        (prevIdx (j + 1)) :=
    hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [hx0] at h0
  change (specRhoDrift cG (protocolData W.CS P N1 k) (j + 1)).lo' ≤
    (specRhoDrift cG (protocolData W.CS P N1 k) (j + 1)).f (x t)
  change cG.box.rhoDriftLoR * Readout.tiltS (protocolData W.CS P N1 k) (j + 1 - 1) ≤
    Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P (x t) (prevIdx (j + 1)) -
      Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).x0 (prevIdx (j + 1))
  linarith

end Leaves
end AffineCore
