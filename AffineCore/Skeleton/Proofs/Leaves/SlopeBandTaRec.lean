/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.SlotsRec
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GrowthTrackStanding

/-!
# The slope at the start of the blend

We prove `SlopeBandTaRec`: at every generic stage, along a growth run in its recovered bands that
solves the growth field, the slope `Ω/Θ` of the newest layer at the start of the blend, divided by
`u*`, lies in `[1 - kLogCoef εs, 1 + kLogCoef εs]`. The band comes from the eigen ratio window
`GexpEigenRec`.
-/

public section

open Set

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Skeleton.StageAux in
/-- At every generic stage the slope of the top layer at `t_a` lies in its band. Derived from
`GexpEigenRec`. -/
theorem SlopeBandTaRec.proof (hrow : GexpEigenRec) : SlopeBandTaRec := by
  intro d hst pd Sset hrec hx
  have hG := hst.growthFacts
  have hHg := hst.hitsGap
  have h4K := GrowthTrackStanding.four_Krow_le d hst hst.hDom.kEigen_domG
  have hIn := GrowthTrackStanding.inputs_of_standing d hst hrow h4K
  have htf : Sset.tin + BoxesGrowth.taMaxG d.cG pd d.j ≤ Sset.thor := hG.taMax_fit
  have ht0 : 0 ≤ BoxesGrowth.taMaxG d.cG pd d.j := hG.taMax_nonneg
  have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor :=
    ODE.hitTime_mem (show Sset.tin ≤ Sset.thor by linarith)
  have hthor : Sset.thor ∈ Icc Sset.tin Sset.thor := ⟨by linarith, le_rfl⟩
  have hA : ∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InAssumed (Sset.virtualGrowth pd.pr pd.th t) :=
    fun t ht ↦ RecoverGTop.gAssumed_of_gRecovered d hst (hrec t ht)
  have hbb := GrowthTrackStanding.band_and_box d hst hIn hthor ⟨hx,
      Protocol.StageSetup.StageLeaves.virtualGrowth_self, hA⟩
  have h := hbb.1 _ hta
  obtain ⟨ _, -, -, heig ⟩ :=
    hIn _ hthor _ hx (Protocol.StageSetup.StageLeaves.virtualGrowth_self) hA
  have hδ1 : d.L.kEigen * d.epsS < 1 := by
    have h1 : d.L.kEigen * d.epsS ≤ d.eps := hst.hsmall.eigen_eps
    have h2 : d.eps ≤ min (min (1 / 4) d.P.sStar) d.W.Ctl := hst.hεle
    have h3 : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hus : 0 < Readings.ustar pd.pr.eta Sset.P (Sset.ta pd.pr pd.th)
      (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) (Fin.last d.j) :=
    lt_of_lt_of_le (mul_pos (by linarith) hHg.ustar0_pos) (heig _ hta).1
  change Readings.slope (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) (Fin.last d.j) /
      Readings.ustar pd.pr.eta Sset.P (Sset.ta pd.pr pd.th)
        (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) (Fin.last d.j) ∈
    Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS)
  exact ⟨(le_div_iff₀ hus).2 h.1, (div_le_iff₀ hus).2 h.2⟩

end AffineCore.Leaves
