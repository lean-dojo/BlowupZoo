/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GrowthTrackStanding

/-!
# Lower recovery of growth box 7: the slope ratio `Ω / (u*₀ Θ)` of the new layer

We prove `GrowthTopSlopeRatioLowerStatement`, the stage-schema leaf for the lower edge of growth box
7 at every generic stage. The box is the slope ratio `Ω / (u*₀ Θ)` of the new layer, recovered in
`[rLoR, rHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

open Set

namespace AffineCore.Leaves

open Skeleton Skeleton.StageAux Protocol in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the slope ratio `Ω / (u*₀ Θ)` of the new layer stays
at or above the lower edge of its recovered band `[rLoR, rHiR]`. It is derived from
`GexpEigenRec`. -/
theorem GrowthTopSlopeRatioLowerStatement.proof (hrow : GexpEigenRec) :
    GrowthTopSlopeRatioLowerStatement := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst
    unfold AtStage.RecoverGLower
    intro pd Sset hn c hc x hx hx0 hA t ht
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨ n, rfl ⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hget :
        ((recordOf ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩).growth pd
          (n + 1)).get ⟨7, hn⟩ =
        BoxesGrowth.specSlopeRatio cG pd (n + 1) := rfl
    rw [hget]
    have hIn := GrowthTrackStanding.inputs_of_standing _ hst hrow
      (GrowthTrackStanding.four_Krow_le _ hst hst.hDom.kEigen_domG)
    exact ((GrowthTrackStanding.band_and_box _ hst hIn hc ⟨hx, hx0, hA⟩).2 t ht).1

end AffineCore.Leaves
