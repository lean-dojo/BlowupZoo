/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Upper recovery of growth box 5: the drift of `ρ` of the previous layer

We prove `GrowthPrevLogLengthDriftUpperStatement`, the stage-schema leaf for the upper edge of
growth box 5 at every generic stage. The box is the drift of `ρ = log ‖ζ‖` of the previous layer
from its planted value, recovered in `[rhoDriftLoR s_{j-1}, rhoDriftHiR s_{j-1}]` with `s_{j-1}` the
tilt of that layer. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace GrowthPrevLogLengthDriftUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.GrowthRates
  Skeleton.StageAux.RecoverGParentCore Skeleton.StageAux.RecoverGParent Protocol
  Protocol.StageSetup Protocol.StageSetup.Boxes

/-- Along a generic growth run, `ρ` of the previous layer rises above its planted value by at most
`rhoPrevRate` times the horizon of the stage. -/
private theorem drift_le (d : LeafData) (hst : GenStanding d)
    (hcb : ChartBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    Readings.rho (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
          (prevIdx d.j) ≤
      rhoPrevRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  have hrate : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      |-(∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k * (x s).Omega k *
          (inner ℝ (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k)
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)) *
            inner ℝ (Mat2.perp (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k))
              (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)))
        else 0)| ≤ rhoPrevRate d.cG d.pd d.j := by
    intro s hs
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [abs_neg]
    have hassS := hass s hsI
    have hassS' := hassS
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
    obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS'
    have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
    refine OldStrainState.abs_rhoSum_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
      (prevIdx d.j) (Wb := fun _ ↦ 1)
      (B := fun k ↦ omOldAbs d.cG * Readout.sigma d.pd k.val)
      (Θ := fun k ↦ oldTiltSum d.cG d.pd d.j k)
      (zeta2_pos_of d hst hcb hrun (prevIdx d.j) le_rfl s hsI)
      (fun k hk ↦ zeta2_pos_of d hst hcb hrun k hk.le s hsI)
      (fun k _ ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · unfold Readings.ramp
      obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
        ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
      have h0' : 0 ≤ d.pd.pr.eta
          ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
      have h1' : d.pd.pr.eta
          ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 :=
        h1
      exact abs_le.2 ⟨by linarith, h1'⟩
    · have hk2 : k.val + 2 ≤ d.j := by
        have := hk; simp [Fin.lt_def, prevIdx] at this; omega
      have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
      exact abs_Omega_old_le hkσ (hold k hk2).1
    · exact (thetaIdx_prev_window_of d hst hcb hassS k hk.le).2
  have hρc : ContinuousOn
      (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j))
      (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    (Along.continuousOn_rho hx (prevIdx d.j) hζ).mono (Icc_subset_Icc le_rfl ht.2)
  have hρd : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t, HasDerivAt
      (fun τ ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x τ) (prevIdx d.j)) _ s :=
    fun s hs ↦ Along.hasDerivAt_rho_ehat hx ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (prevIdx d.j)
      (hζ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hint := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hρc hρd hrate t ⟨ht.1, le_rfl⟩
  rw [hx0] at hint
  have hR : 0 ≤ rhoPrevRate d.cG d.pd d.j := by
    by_cases hlt : (Readout.stageSetup d.pd d.j).tin < t
    · obtain ⟨s, hs⟩ := nonempty_Ioo.2 hlt
      exact (abs_nonneg _).trans (hrate s hs)
    · unfold rhoPrevRate
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hk
      · have hσ := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k
          (by have := hk; simp [Fin.lt_def, prevIdx] at this; omega)
        have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
        have hT := oldTiltSum_nonneg d.cG d.pd d.j k hcb.vthOldHi_nonneg
          (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
        have : 0 < Readout.sigma d.pd (k : ℕ) := hσ
        positivity
      · exact le_rfl
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have h2 : c ≤ (Readout.stageSetup d.pd d.j).thor := hc.2
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2]
  have hbound := hint.trans (mul_le_mul_of_nonneg_left helapsed hR)
  exact (abs_le.1 hbound).2

end GrowthPrevLogLengthDriftUpperStatement

open Leaves.GrowthPrevLogLengthDriftUpperStatement Skeleton.StageAux Skeleton.StageAux.BoxesGrowth
  Skeleton.StageAux.RecoverGParent Protocol Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the drift of `ρ = log ‖ζ‖` of the previous layer from
its planted value stays at or below the upper edge of its recovered band
`[rhoDriftLoR s_{j-1}, rhoDriftHiR s_{j-1}]`, with `s_{j-1}` the tilt of that layer. -/
theorem GrowthPrevLogLengthDriftUpperStatement.proof : GrowthPrevLogLengthDriftUpperStatement := by
  intro d hst
  have hj := hst.one_le
  have hcb : ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hhi := hst.growthFacts.b1_rhoDrift_rate_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hj; simp at this; omega⟩
  dsimp only [LeafData.pd] at hhi ⊢
  intro hn c hc x hx hx0 hIn t ht
  have hdr := drift_le _ hst hcb hc ⟨hx, hx0, hIn⟩ ht
  change (specRhoDrift cG (protocolData W.CS P N1 k) (j + 1)).f (x t) ≤
    (specRhoDrift cG (protocolData W.CS P N1 k) (j + 1)).hi'
  change Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P (x t)
        (prevIdx (j + 1)) -
      Readings.rho (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).x0 (prevIdx (j + 1)) ≤
    cG.box.rhoDriftHiR * Readout.tiltS (protocolData W.CS P N1 k) (j + 1 - 1)
  exact hdr.trans hhi

end Leaves
end AffineCore
