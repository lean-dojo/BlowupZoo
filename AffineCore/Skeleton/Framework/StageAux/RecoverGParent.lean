/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import BoussinesqBlowup.ReducedSystem.Prufer

public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

/-!
# Recovering the amplitude, angle and compact boxes of a later stage

The remaining recovery leaves of the growth phase of a later stage `d.j ≥ 1`. Along a growth run
`GenGrowthRun` that stays in the assumed growth boxes, the amplitudes of the newest layer stay
below their frozen caps (`top_items_of`), the newest coefficients have the signs `TopSigns`
(`topSigns_of`), the older temperature amplitudes stay below their caps (`thetaOld_item_fine_of`),
the angle `psi` stays in its box (`psi_item_box_of`), and every state lies in the compact set
`growthC` (`compact_of`).

The budgets are `TopSignsBudget`, `ThetaOldBudgetFine`, `PsiCapBudget` and `CompactBudget`, and
`RecoverGBudgetsOfStanding` proves every budget in standing. The amplitude ratio, chart, covector
length and flow map recoveries are in
`AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors`.
-/

public section

noncomputable section
open Set
open BoussinesqBlowup
namespace AffineCore.Skeleton.StageAux.RecoverGParent
open BoxesGrowth GrowthRates RecoverGParentCore Protocol Protocol.StageSetup
  Protocol.StageSetup.Boxes Leaves

/-- The assumed upper bound `acoefHiAssumed` of the newest coefficient is nonnegative. -/
private theorem top_items_of_acoefHi_nonneg (d : LeafData) (hst : GenStanding d)
    (htb : OldAmpConsts d) (htop : TopBudget d) :
    0 ≤ HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) := by
  have hNtop : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) :=
    zero_lt_one.trans_le (one_le_Nlay_of d hst (Fin.last d.j))
  have hspos : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos _
  have hhi : d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      Real.pi / 2 := htop.quarter
  have hvA : 0 ≤ d.cG.box.vthTopHiA := by
    have h1 := hst.hcG.strict.vthTopHi
    have h2 := hst.hcG.b1_vthTopHiR_one_le
    linarith
  have hsin0 : 0 ≤ Real.sin (d.cG.box.vthTopHiA *
      (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hvA hspos.le)
      (hhi.trans (by linarith [Real.pi_pos]))
  unfold HitsFromBoxes.acoefHiAssumed
  refine div_nonneg ?_ (mul_nonneg hNtop.le htop.chiLoA_pos.le)
  have h1 : 0 ≤ (1 + d.cG.box.aPrevA) *
      (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) ^ 2 *
      Real.sin (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) := by
    have : 0 ≤ 1 + d.cG.box.aPrevA := by linarith [htop.aPrevA_nonneg]
    positivity
  have h2 : 0 ≤ HitsFromBoxes.oldMassA d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    unfold HitsFromBoxes.oldMassA
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · have : 0 ≤ 1 + d.cG.box.aOldA := by linarith [htb.aOldA_nonneg]
      positivity
    · exact le_rfl
  positivity

/-- Recovery of the amplitude boxes of the newest layer: along a growth run `|Theta|` and `|Omega|`
stay below their frozen caps. -/
theorem top_items_of (d : LeafData) (hst : GenStanding d) (htb : OldAmpConsts d)
    (htop : TopBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hts : TopSigns d c x) {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |(x t).Theta (Fin.last d.j)| ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) ∧
      |(x t).Omega (Fin.last d.j)| ≤ (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (Fin.last d.j) :=
          by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hΘ0 : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.seed := by
    have key : ∀ j' : ℕ, j' = n + 1 →
        (Readout.stageSetup d.pd j').x0.Theta (Fin.last j') = (Readout.stageSetup d.pd
            j').inp.seed := by
      intro j' h; subst h; exact pf.top_Theta
    exact key d.j hn
  have hseed : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
  have hus : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).ustar0_pos
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hsigns := top_signs_of d hst hx hx0 hts
  have hP0 : Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) =
      -(Readout.stageSetup d.pd d.j).inp.seed := by unfold Readings.Pamp; rw [hΘ0]
  have hSeed : (Frozen.ofStage d.cG.cap d.pd d.j).seedAmp = -(Readout.stageSetup d.pd
      d.j).inp.seed := by cas
  have hPmono : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) ≤ Readings.Pamp (x s)
          (Fin.last d.j) := by
    intro s hs
    have hc' := continuousOn_Pamp_of_solvesOn hx (Fin.last d.j)
    have hmono := ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (f := fun τ ↦
        Readings.Pamp (x τ) (Fin.last
        d.j))
      hc' (fun τ hτ ↦ (Along.hasDerivAt_Theta hx hτ (Fin.last d.j)).neg) (fun τ hτ ↦ by
        have h1 := (hts τ hτ).1
        have h2 := (hsigns τ (Ioo_subset_Icc_self hτ)).2
        change 0 ≤ -(Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P τ (x τ) (Fin.last
            d.j) *
          (x τ).Omega (Fin.last d.j))
        nlinarith)
    have h := hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    simp only at h
    rw [hx0] at h
    exact h
  have hPpos : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.Pamp (x s) (Fin.last d.j) :=
    fun s hs ↦ by have := (hsigns s hs).1; unfold Readings.Pamp; linarith
  have hclamp : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (x s).Theta (Fin.last d.j) ≤ -((Frozen.ofStage d.cG.cap d.pd d.j).seedAmp / 2) := by
    intro s hs
    have h := hPmono s hs
    rw [hP0] at h
    unfold Readings.Pamp at h
    rw [hSeed]
    linarith
  have hΩle : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      |(x s).Omega (Fin.last d.j)| ≤ (1 + d.cG.box.slopeMu) *
        (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 * Readings.Pamp (x s) (Fin.last d.j) := by
    intro s hs
    have hassS := hass s hs
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS
    obtain ⟨-, -, -, -, -, -, -, hslope, -⟩ := hassS
    rw [SlopeRatio.slopeRatio_eq_div (hclamp s hs)] at hslope
    obtain ⟨-, hhi⟩ := hslope
    have hΘneg := (hsigns s hs).1
    have hΩneg := (hsigns s hs).2
    rw [div_le_iff₀ hus, div_le_iff_of_neg hΘneg] at hhi
    unfold Readings.Pamp
    rw [abs_of_neg hΩneg]
    nlinarith
  have hNtop : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) :=
    zero_lt_one.trans_le (one_le_Nlay_of d hst (Fin.last d.j))
  have hmu : 0 ≤ (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
    have hs7 := hass _ ⟨le_rfl, ht.1.trans ht.2⟩
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hs7
    obtain ⟨-, -, -, -, -, -, -, hslope, -⟩ := hs7
    have : 1 - d.cG.box.slopeMu ≤ 1 + d.cG.box.slopeMu := hslope.1.trans hslope.2
    have : 0 ≤ 1 + d.cG.box.slopeMu := by linarith [htop.slopeMu_lt_one]
    exact mul_nonneg this hus.le
  have hspos : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos _
  have hlo0 : 0 ≤ d.cG.box.vthTopLoA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) :=
    mul_nonneg hst.hcG.b1_vthTopLoA_nonneg hspos.le
  have hhi : d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      Real.pi / 2 := htop.quarter
  have hAcoef_nn := top_items_of_acoefHi_nonneg d hst htb htop
  have hbridge := sharp_le_topRateBox d htb.A0_nonneg (by linarith [htop.aPrevA_nonneg])
    (mul_nonneg hNtop.le htop.chiLoA_pos.le) hmu
  have hRate_nn : 0 ≤ GrowthAdequate.topRateBox d.cG d.pd d.j :=
    (mul_nonneg hAcoef_nn hmu).trans hbridge
  have hrate : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (Fin.last d.j) *
        Readings.slope (x s) (Fin.last d.j)| ≤ GrowthAdequate.topRateBox d.cG d.pd d.j := by
    intro s hs
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hΘneg := (hsigns s hsI).1
    have hPs := hPpos s hsI
    have hapos := (hts s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).1
    have hassS := hass s hsI
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj] at hassS
    have hale := HitsFromBoxes.acoef_top_le_assumed d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) d.pd.pr.eta s (x s) hj
      (fun τ ↦ eta_mem_unit hst.hP τ) hNtop hth0.z2 (hx.mem s hsI) htop.chiLoA_pos hσpos hlo0
      hhi hassS
    have hΩs := hΩle s hsI
    have hslope : |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (Fin.last
        d.j) *
        Readings.slope (x s) (Fin.last d.j)| =
        |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (Fin.last d.j)| *
          |(x s).Omega (Fin.last d.j)| / Readings.Pamp (x s) (Fin.last d.j) := by
      unfold Readings.slope Readings.Pamp
      rw [abs_mul, abs_div, show |(x s).Theta (Fin.last d.j)| = -((x s).Theta (Fin.last d.j)) from
        abs_of_neg hΘneg]
      ring
    rw [hslope, div_le_iff₀ hPs, abs_of_pos hapos]
    calc Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) (Fin.last d.j) *
          |(x s).Omega (Fin.last d.j)|
        ≤ HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
            (Frozen.ofStage d.cG.cap d.pd d.j) *
          ((1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
            Readings.Pamp (x s) (Fin.last d.j)) :=
          mul_le_mul hale hΩs (abs_nonneg _) hAcoef_nn
      _ = HitsFromBoxes.acoefHiAssumed d.cG.box (Readout.stageSetup d.pd d.j).P
            (Frozen.ofStage d.cG.cap d.pd d.j) *
          ((1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) *
            Readings.Pamp (x s) (Fin.last d.j) := by ring
      _ ≤ GrowthAdequate.topRateBox d.cG d.pd d.j * Readings.Pamp (x s) (Fin.last d.j) :=
          mul_le_mul_of_nonneg_right hbridge hPs.le
  have hPt : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin t, 0 < Readings.Pamp (x s) (Fin.last d.j)
      :=
    fun s hs ↦ hPpos s ⟨hs.1, hs.2.trans ht.2⟩
  have hxT : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin t x :=
    hx.mono le_rfl ht.2
  have hup := Pamp_le_mul_exp_of_abs_rate hxT (Fin.last d.j) hPt hrate ⟨ht.1, le_rfl⟩
  rw [hx0, hP0] at hup
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2, hc.2]
  have hcapT : (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) =
      |(Readout.inputs d.pd d.j).seed| *
        Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
          (Readout.inputs d.pd d.j).horizon) := by
    simp only [Frozen.ofStage, Fin.val_last, ite_true]
  have hcapO : (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (Fin.last d.j) =
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay *
        (|(Readout.inputs d.pd d.j).seed| *
          Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
            (Readout.inputs d.pd d.j).horizon)) / Readout.sigma d.pd (d.j - 1) := by
    simp only [Frozen.ofStage, Fin.val_last, ite_true]
  have hseedabs : |(Readout.inputs d.pd d.j).seed| = -(Readout.stageSetup d.pd d.j).inp.seed := by
    change |(Readout.stageSetup d.pd d.j).inp.seed| = _
    exact abs_of_neg hseed
  have hPbound : Readings.Pamp (x t) (Fin.last d.j) ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) := by
    rw [hcapT, hseedabs]
    have hS0 : 0 ≤ -(Readout.stageSetup d.pd d.j).inp.seed := by linarith
    calc Readings.Pamp (x t) (Fin.last d.j)
        ≤ -(Readout.stageSetup d.pd d.j).inp.seed *
            Real.exp (GrowthAdequate.topRateBox d.cG d.pd d.j *
              (t - (Readout.stageSetup d.pd d.j).tin)) := hup
      _ ≤ -(Readout.stageSetup d.pd d.j).inp.seed *
            Real.exp (GrowthAdequate.topRateBox d.cG d.pd d.j *
              (Readout.stageSetup d.pd d.j).inp.horizon) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left helapsed
              hRate_nn))
            hS0
      _ ≤ _ := mul_le_mul_of_nonneg_left htop.theta hS0
  have hΘabs : |(x t).Theta (Fin.last d.j)| = Readings.Pamp (x t) (Fin.last d.j) := by
    unfold Readings.Pamp; exact abs_of_neg (hsigns t ht).1
  refine ⟨by rw [hΘabs]; exact hPbound, ?_⟩
  have hcapT0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) :=
    (hPpos t ht).le.trans hPbound
  calc |(x t).Omega (Fin.last d.j)|
      ≤ (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          Readings.Pamp (x t) (Fin.last d.j) := hΩle t ht
    _ ≤ (1 + d.cG.box.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 *
          (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) :=
        mul_le_mul_of_nonneg_left hPbound hmu
    _ ≤ d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / Readout.sigma d.pd (d.j - 1) *
          (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (Fin.last d.j) :=
        mul_le_mul_of_nonneg_right htop.omega hcapT0
    _ = (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (Fin.last d.j) := by grind

/-- With `eta = 1` on `[1, ∞)`, the ramp of a layer is `1` from `tin + 1/Gam` on. -/
theorem ramp_eq_one_of_le {m : ℕ} {eta : ℝ → ℝ} (hη : ∀ s : ℝ, 1 ≤ s → eta s = 1)
    (P : Planting m) (i : Fin m) (hΓ : 0 < P.Gam i) {t : ℝ} (ht : P.tin i + 1 / P.Gam i ≤ t) :
    Readings.ramp eta P t i = 1 := by
  unfold Readings.ramp
  apply hη
  have : 1 / P.Gam i ≤ t - P.tin i := by linarith
  have := mul_le_mul_of_nonneg_left this hΓ.le
  rwa [mul_one_div_cancel hΓ.ne'] at this

/-- In standing, the ramp of the layer under the newest is `1` from the planting time on. -/
theorem ramp_prev_eq_one_of (d : LeafData) (hst : GenStanding d) {t : ℝ}
    (ht : (Readout.stageSetup d.pd d.j).tin ≤ t) :
    Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (prevIdx d.j) = 1 := by
  have hj := hst.one_le
  have hP : (Readout.stageSetup d.pd d.j).P = (Readout.stageOut d.pd d.j).P := rfl
  have htin : (Readout.stageOut d.pd d.j).P.tin ⟨d.j - 1, by omega⟩ = Readout.tIn d.pd (d.j - 1) :=
    ReadoutDict.stageOut_P_tin_eq d.pd d.j (d.j - 1) (by omega)
  have hGam : (Readout.stageOut d.pd d.j).P.Gam ⟨d.j - 1, by omega⟩ =
      (Readout.inputs d.pd (d.j - 1)).Gam :=
    ReadoutDict.stageOut_P_Gam_eq d.pd d.j (d.j - 1) (by omega)
  have hSd : d.S = Protocol.readout d.W d.P d.N1 d.k := rfl
  obtain ⟨hΓ, hdone⟩ := hst.hH.ramp_done d.j hj (by omega)
  obtain ⟨ha, hb, hc, hd⟩ := hst.hH.times d.j hj (by omega)
  rw [hSd] at hΓ hdone ha hb hc hd
  have hdj : d.j = d.j - 1 + 1 := by omega
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tIn d.j = Readout.tIn d.pd (d.j - 1) := by
    conv_lhs => rw [hdj]
    exact Bridge.readout_tIn_succ d.W d.P d.N1 d.k (d.j - 1)
  have e2 : (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k d.j =
      (Readout.inputs d.pd (d.j - 1)).Gam := by
    conv_lhs => rw [hdj]
    exact ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k (d.j - 1)
  have e3 : (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) = (Readout.stageSetup d.pd d.j).tin :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  rw [hP]
  refine ramp_eq_one_of_le hst.hP.eta_one (Readout.stageOut d.pd d.j).P ⟨d.j - 1, by omega⟩
    (by rw [hGam, ← e2]; exact hΓ) ?_
  rw [htin, hGam, ← e1, ← e2, one_div]
  linarith [hdone, ha, hb, hc, hd, e3, ht]

/-- The budget for the signs of the newest coefficients: a positive lower tilt `ϑlo`, the top tilt
band below `π/2`, and a gradient floor `aFl` that beats the base amplitude. -/
structure TopSignsBudget (d : LeafData) (ϑlo aFl : ℝ) : Prop where
  /-- The lower top tilt is positive. -/
  lo_pos : 0 < ϑlo
  /-- The top tilt band times the planting angle is at most `π/2`. -/
  vthTopHi_le : d.cG.box.vthTopHiA * Readout.tiltS d.pd d.j ≤ Real.pi / 2
  /-- The gradient floor factor is nonnegative. -/
  aFl_nonneg : 0 ≤ aFl
  /-- The base amplitude is below `aFl sigma (j - 1)^2 sin ϑlo`. -/
  num_pos :
    |(Readout.stageSetup d.pd d.j).P.A0| < aFl * Readout.sigma d.pd (d.j - 1) ^ 2 * Real.sin ϑlo

/-- Along a growth run with the top relative tilt at least `ϑlo` and the gradient below at least
`aFl sigma (j - 1)^2`, the newest coefficients have the signs `TopSigns`. -/
theorem topSigns_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (htb : OldAmpConsts d) {ϑlo aFl : ℝ} (hsb : TopSignsBudget d ϑlo aFl) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hϑ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ϑlo ≤ relTilt (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j))
    (hAfl : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      aFl * Readout.sigma d.pd (d.j - 1) ^ 2 ≤
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)) : TopSigns d c x := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  intro s hs
  have hsI := Ioo_subset_Icc_self hs
  have hassS := hass s hsI
  have hassS' := hassS
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
  obtain ⟨hprev, -, hvtop, -, hchi, -, haprev, -, -, hold, -⟩ := hassS'
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hspos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos
  have hs_top : 0 < Readout.tiltS d.pd d.j := by
    have := hspos (Fin.last d.j); simpa [Frozen.ofStage] using this
  have hφprev : tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
    have pf := plantingFacts_of_standing d hst hn
    have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
        (prevIdx d.j) 0 = 0 := by
      have key : ∀ j' : ℕ, j' = n + 1 → Readings.zeta (Readout.stageSetup d.pd j').P
          (Readout.stageSetup d.pd j').x0 (prevIdx j') 0 = 0 := by
        intro j' h; subst h; exact pf.land_zeta1
      exact key d.j hn
    have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
        Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
      ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
    have hζ2prev : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
        Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
      intro s hs
      have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
      exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
    exact GrowthExact.tiltChart_prev_eq_zero hx hj hdet hζ2prev (by rw [hx0]; exact hz0) s hsI
  have h2top : 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 1 :=
    lt_of_le_of_lt hth0.z2 ((hx.mem s hsI (Fin.last d.j)).2.2 (by simp))
  have hchart : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1 :=
    fun k hk ↦ zeta2_pos_of d hst hcb hrun k
      (by have := Fin.lt_def.1 hk; simp [Fin.le_def, prevIdx, Fin.val_last] at this ⊢; omega) s hsI
  have hζtop : Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) ≠ 0 :=
    fun h ↦ by rw [h] at h2top; simp at h2top
  have e_s : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := by rfl
  rw [e_s] at hvtop
  have hrel : relTilt (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) =
      tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) -
        tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) := by
    unfold relTilt
    rw [dite_eq_right (by simp [Fin.val_last]; omega)]
    rfl
  have hϑlo : ϑlo ≤
      tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) -
        tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) := by grind
  have hϑhi : tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) -
        tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) ≤
      d.cG.box.vthTopHiA * Readout.tiltS d.pd d.j := by rw [← hrel]; exact hvtop.2
  have hϑpos : 0 < ϑlo := hsb.lo_pos
  constructor
  · have hNtop : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) :=
      zero_lt_one.trans_le (one_le_Nlay_of d hst (Fin.last d.j))
    have hprev_lt : prevIdx d.j < Fin.last d.j :=
      Fin.lt_def.2 (by simp [prevIdx, Fin.val_last]; omega)
    have hσ2 : 0 < Readout.sigma d.pd (d.j - 1) ^ 2 := by
      have := hσpos (prevIdx d.j) (by simp [prevIdx]; omega)
      have e :
          (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = Readout.sigma d.pd (d.j - 1) := rfl
      rw [e] at this; positivity
    have hw : Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (prevIdx d.j) = 1 :=
      ramp_prev_eq_one_of d hst hsI.1
    have hAprev := hAfl s hsI
    have hApos : 0 ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) :=
      le_trans (mul_nonneg hsb.aFl_nonneg hσ2.le) hAprev
    have hsin : Real.sin ϑlo ≤
        Real.sin (tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) -
          tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hϑhi.trans hsb.vthTopHi_le) hϑlo
    have hsin0 : 0 ≤ Real.sin ϑlo :=
      Real.sin_nonneg_of_nonneg_of_le_pi hϑpos.le
        ((hϑlo.trans (hϑhi.trans hsb.vthTopHi_le)).trans (by linarith [Real.pi_pos]))
    have hfloor : aFl * Readout.sigma d.pd (d.j - 1) ^ 2 * Real.sin ϑlo ≤
        Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (prevIdx d.j) *
          Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) *
          Real.sin
            (Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) 0)) := by
      rw [hw, one_mul]
      exact mul_le_mul hAprev hsin hsin0 hApos
    have hk0 : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
        0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k *
          Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k *
          Real.sin
            (Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k 0)) := by
      intro k hk
      have hkp : k ≤ prevIdx d.j := by
        have := Fin.lt_def.1 hk; simp [Fin.le_def, prevIdx, Fin.val_last] at this ⊢; omega
      have hw0 : 0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k :=
        (eta_mem_unit hst.hP _).1
      have hA0 : 0 ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k := by
        rcases lt_or_eq_of_le hkp with hko | hke
        · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hko; simp [prevIdx] at this; omega
          obtain ⟨hlo, -, -⟩ := Aamp_old_window_of d hst htb hassS k hk2
          have h1a : 0 ≤ 1 - d.cG.box.aOldA := by linarith [htb.aOldA_lt_one]
          exact le_trans (mul_nonneg h1a (sq_nonneg _)) hlo
        · rw [hke]; exact hApos
      have hθ := thetaIdx_prev_window_of d hst hcb hassS k hkp
      have hang :
          Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
          Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k 0) =
          OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) k (prevIdx d.j) +
            (tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) -
              tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)) := by
        unfold OldStrainState.thetaIdx tiltChart; ring
      have habs := hθ.2
      rw [abs_of_nonneg hθ.1] at habs
      have hcap := hcb.tilt_lt k hkp
      have hϖ0 : 0 ≤ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi :=
        (abs_nonneg _).trans (abs_le.2 hprev)
      have hsinθ : 0 ≤ Real.sin (Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s)
          (Fin.last d.j) 0) -
          Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) k 0)) := by
        rw [hang]
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, hϑlo, hϑpos]) ?_
        linarith [habs, hcap, hϑhi, hsb.vthTopHi_le, hϖ0, Real.pi_pos]
      exact mul_nonneg (mul_nonneg hw0 hA0) hsinθ
    have hD : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)‖ ≤
        (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiHiA :=
      mul_le_mul_of_nonneg_left hchi.2 hNtop.le
    have hDpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiHiA :=
      mul_pos hNtop (lt_of_lt_of_le (norm_pos_iff.2 hζtop) hchi.2)
    have hfl :=
      GrowthReadings.acoef_floor_of_windows_abs d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
        (Fin.last d.j) (prevIdx d.j) hprev_lt _ _ hsb.num_pos.le h2top hchart hNtop hD hk0 hfloor
    exact lt_of_lt_of_le (div_pos (by linarith [hsb.num_pos]) hDpos) hfl
  · unfold Readings.bcoef
    have hN : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) :=
      zero_le_one.trans (one_le_Nlay_of d hst (Fin.last d.j))
    refine mul_nonneg hN ?_
    rw [RecoverG.Readings.zeta_one_eq_norm_mul_sin _ _ _ hζtop]
    refine mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · have : tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) =
          Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) := rfl
      rw [← this]
      linarith [hφprev, hϑlo, hϑpos]
    · have : tiltChart (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) =
          Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) := rfl
      rw [← this]
      have hcap := hcb.tilt_lt (prevIdx d.j) le_rfl
      have h0 : 0 ≤ oldTiltSum d.cG d.pd d.j (prevIdx d.j) :=
        oldTiltSum_nonneg d.cG d.pd d.j _ hcb.vthOldHi_nonneg
          (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
      linarith [hprev.2, hϑhi, hsb.vthTopHi_le, Real.pi_pos]

/-- The fine budget for the older temperature amplitudes: their growth over the horizon stays below
`ThetaOldCoef`. -/
structure ThetaOldBudgetFine (d : LeafData) : Prop where
  /-- The older amplitude band is nonnegative. -/
  aOldA_nonneg : 0 ≤ d.cG.box.aOldA
  /-- The older amplitude band is below `1`. -/
  aOldA_lt_one : d.cG.box.aOldA < 1
  /-- The fine growth factor of each older layer is at most `ThetaOldCoef`. -/
  cap : ∀ i : Fin (d.j + 1), i < prevIdx d.j →
    Real.exp (thetaOldRateFine d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      d.cG.cap.ThetaOldCoef

/-- In the assumed growth boxes, the angle of each layer up to the one under the newest from the
base direction is at most `vthOldHiA tiltS 0 + tiltSumBetween`. -/
private theorem abs_tilt_add_psi_le_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {x : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j) :
    |tiltChart (Readout.stageSetup d.pd d.j).P x i + x.psi| ≤
      d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
        tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i := by
  have hj := hst.one_le
  have hθ := thetaIdx_window_of d hst hcb hass ⟨0, by omega⟩ i (Fin.le_def.2 (Nat.zero_le _)) hi
  have hass' := hass
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvth⟩ := hass'
  obtain ⟨hlo, hhi⟩ := hvth ⟨0, by omega⟩ (by simp; omega)
  have hrel : relTilt (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ =
      tiltChart (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ + x.psi := by
    unfold relTilt; rw [dite_eq_left rfl]
  have hdecomp : tiltChart (Readout.stageSetup d.pd d.j).P x i + x.psi =
      relTilt (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ +
        OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ i := by
    rw [hrel]; unfold OldStrainState.thetaIdx; ring
  rw [hdecomp]
  have hs0 : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s ⟨0, by omega⟩ :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos _
  have h0 : 0 ≤ relTilt (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ :=
    le_trans (mul_nonneg hcb.vthOldLo_nonneg hs0.le) hlo
  have e : (Frozen.ofStage d.cG.cap d.pd d.j).s ⟨0, by omega⟩ = Readout.tiltS d.pd 0 := rfl
  rw [e] at hhi
  calc |relTilt (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ +
        OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ i|
      ≤ |relTilt (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩| +
        |OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P x ⟨0, by omega⟩ i| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add (by rw [abs_of_nonneg h0]; exact hhi) hθ.2

/-- Along a growth run, the log rate `acoef · slope` of an older layer is at most
`thetaOldRateFine`. -/
theorem logPDot_abs_le_fine_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (htb : OldAmpConsts d) {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i < prevIdx d.j)
    {s : ℝ} (hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i *
        Readings.slope (x s) i| ≤ thetaOldRateFine d.cG d.pd d.j i := by
  have ⟨_, _, hass⟩ := hrun
  have hj := hst.one_le
  have hi2 : i.val + 2 ≤ d.j := by have := Fin.lt_def.1 hi; simp [prevIdx] at this; omega
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hσi : 0 < Readout.sigma d.pd i.val := hσpos i (by omega)
  have h1a : 0 < 1 - d.cG.box.aOldA := by linarith [htb.aOldA_lt_one]
  have hNi : 0 < (Readout.stageSetup d.pd d.j).P.Nlay i :=
    zero_lt_one.trans_le (one_le_Nlay_of d hst i)
  have hassS := hass s hsI
  obtain ⟨hAlo, -, hPs⟩ := Aamp_old_window_of d hst htb hassS i hi2
  have hζ2i := zeta2_pos_of d hst hcb hrun i hi.le s hsI
  have hchart : ∀ k : Fin (d.j + 1), k < i →
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1 :=
    fun k hk ↦ zeta2_pos_of d hst hcb hrun k (hk.le.trans hi.le) s hsI
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i ≠ 0 :=
    fun h ↦ by rw [h] at hζ2i; simp at hζ2i
  have hζn : 0 < ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ := norm_pos_iff.2 hζ
  have ha :=
    abs_acoef_le_calG d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i hζ2i hchart hNi
  have hG := abs_calGState_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i
  have hbase := abs_tilt_add_psi_le_of d hst hcb hassS i hi.le
  have hterms : (∑ k : Fin (d.j + 1), if k < i then
      |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| *
        |Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k| *
        |OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) k i| else 0) ≤
      ∑ k : Fin (d.j + 1), if k < i then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
          tiltSumBetween d.cG d.pd d.j k i else 0 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hk; omega
      obtain ⟨hAklo, hAkhi, -⟩ := Aamp_old_window_of d hst htb hassS k hk2
      obtain ⟨h0, h1⟩ := eta_mem_unit hst.hP
        ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
      have hw : |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| ≤ 1 := by
        unfold Readings.ramp
        have h0' : 0 ≤ d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0
        have h1' : d.pd.pr.eta ((Readout.stageSetup d.pd d.j).P.Gam k *
            (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 := h1
        exact abs_le.2 ⟨by linarith, h1'⟩
      have hA : |Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k| ≤
          (1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2 := by
        refine abs_le.2 ⟨?_, hAkhi⟩
        have : 0 ≤ Readout.sigma d.pd k.val ^ 2 := sq_nonneg _
        nlinarith [htb.aOldA_nonneg]
      have hθ := (thetaIdx_window_of d hst hcb hassS k i hk.le hi.le).2
      have h0A : 0 ≤ (1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2 := by grind
      exact mul_le_mul (mul_le_mul hw hA (abs_nonneg _) zero_le_one) hθ (abs_nonneg _)
        (by rw [one_mul]; exact h0A)
    · exact le_rfl
  have hnum : |GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i| ≤
      |(Readout.stageSetup d.pd d.j).P.A0| *
        (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
          tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i) +
      ∑ k : Fin (d.j + 1), if k < i then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
          tiltSumBetween d.cG d.pd d.j k i else 0 :=
    hG.trans (add_le_add (mul_le_mul_of_nonneg_left hbase (abs_nonneg _)) hterms)
  have hnum0 : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| *
        (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
          tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i) +
      ∑ k : Fin (d.j + 1), if k < i then
        1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
          tiltSumBetween d.cG d.pd d.j k i else 0 := (abs_nonneg _).trans hnum
  have hassS' := hassS
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
  obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS'
  have hΩ : |(x s).Omega i| ≤ omOldAbs d.cG * Readout.sigma d.pd i.val :=
    abs_Omega_old_le (hσpos i (by omega)) (hold i hi2).1
  have hB : 0 ≤ omOldAbs d.cG * Readout.sigma d.pd i.val :=
    mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hσi.le
  have hslope : |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i *
      Readings.slope (x s) i| =
      |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i| * |(x s).Omega i| /
        Readings.Pamp (x s) i := by
    unfold Readings.slope Readings.Pamp
    rw [abs_mul, abs_div, show |(x s).Theta i| = -((x s).Theta i) from abs_of_neg (by
      have : 0 < -((x s).Theta i) := hPs; linarith)]
    ring
  rw [hslope, ha, div_le_iff₀ hPs]
  have hNz : 0 < (Readout.stageSetup d.pd d.j).P.Nlay i *
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ := mul_pos hNi hζn
  rw [div_mul_eq_mul_div, div_le_iff₀ hNz]
  unfold thetaOldRateFine
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hAdef : Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) i =
      (Readout.stageSetup d.pd d.j).P.Nlay i *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ * Readings.Pamp (x s) i := rfl
  have hAlo' : (1 - d.cG.box.aOldA) * Readout.sigma d.pd i.val ^ 2 ≤
      (Readout.stageSetup d.pd d.j).P.Nlay i *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ * Readings.Pamp (x s) i := by
    linarith
  calc |GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i| *
        |(x s).Omega i| * ((1 - d.cG.box.aOldA) * Readout.sigma d.pd i.val ^ 2)
      ≤ (|(Readout.stageSetup d.pd d.j).P.A0| *
          (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
            tiltSumBetween d.cG d.pd d.j ⟨0, by omega⟩ i) +
          ∑ k : Fin (d.j + 1), if k < i then
            1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
              tiltSumBetween d.cG d.pd d.j k i else 0) *
        (omOldAbs d.cG * Readout.sigma d.pd i.val) *
        ((Readout.stageSetup d.pd d.j).P.Nlay i *
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ * Readings.Pamp (x s) i) :=
        mul_le_mul (mul_le_mul hnum hΩ (abs_nonneg _) hnum0) hAlo' (by positivity)
          (mul_nonneg hnum0 hB)
    _ = _ := by ring

/-- Recovery of the older temperature amplitude boxes: along a growth run each `|Theta|` stays below
its frozen cap. -/
private theorem thetaOld_item_fine_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (htb : OldAmpConsts d) (htf : ThetaOldBudgetFine d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i < prevIdx d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |(x t).Theta i| ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap i := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hi2 : i.val + 2 ≤ d.j := by have := Fin.lt_def.1 hi; simp [prevIdx] at this; omega
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hσi : 0 < Readout.sigma d.pd i.val := hσpos i (by omega)
  have h1a : 0 < 1 - d.cG.box.aOldA := by linarith [htb.aOldA_lt_one]
  have hP : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, 0 < Readings.Pamp (x s) i :=
    fun s hs ↦ (Aamp_old_window_of d hst htb (hass s hs) i hi2).2.2
  have hrate := fun s (hs : s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t) ↦
    logPDot_abs_le_fine_of d hst hcb htb hrun i hi ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hPt : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin t, 0 < Readings.Pamp (x s) i :=
    fun s hs ↦ hP s ⟨hs.1, hs.2.trans ht.2⟩
  have hxT : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin t x :=
    hx.mono le_rfl ht.2
  have hup := Pamp_le_mul_exp_of_abs_rate hxT i hPt hrate ⟨ht.1, le_rfl⟩
  rw [hx0] at hup
  have hcap : (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap i =
      d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i := by
    simp only [Frozen.ofStage]
    rw [ite_eq_right (by omega)]
  rw [hcap]
  have hP0 : 0 < Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i := by grind
  have hR : 0 ≤ thetaOldRateFine d.cG d.pd d.j i := by
    by_cases hlt : (Readout.stageSetup d.pd d.j).tin < t
    · obtain ⟨s, hs⟩ := nonempty_Ioo.2 hlt
      exact (abs_nonneg _).trans (hrate s hs)
    · have hassT := hass t ht
      have hbase := abs_tilt_add_psi_le_of d hst hcb hassT i hi.le
      have hb0 := (abs_nonneg _).trans hbase
      have hSnn : 0 ≤ ∑ k : Fin (d.j + 1), if k < i then
          1 * ((1 + d.cG.box.aOldA) * Readout.sigma d.pd k.val ^ 2) *
            tiltSumBetween d.cG d.pd d.j k i else (0 : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ by
          split_ifs with hk
          · have : 0 ≤ 1 + d.cG.box.aOldA := by linarith [htb.aOldA_nonneg]
            have hθ := (thetaIdx_window_of d hst hcb hassT k i hk.le hi.le).2
            have h0θ : 0 ≤ tiltSumBetween d.cG d.pd d.j k i := (abs_nonneg _).trans hθ
            positivity
          · exact le_rfl
      unfold thetaOldRateFine
      refine div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hb0) hSnn) ?_)
        (by positivity)
      exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hσi.le
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2, hc.2]
  have habs : |(x t).Theta i| = Readings.Pamp (x t) i := by
    unfold Readings.Pamp
    have : 0 < -((x t).Theta i) := hP t ht
    rw [abs_of_neg (by linarith)]
  rw [habs]
  calc Readings.Pamp (x t) i
      ≤ Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i *
          Real.exp (thetaOldRateFine d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin)) :=
        hup
    _ ≤ Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i *
          Real.exp (thetaOldRateFine d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left helapsed hR)) hP0.le
    _ ≤ Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i * d.cG.cap.ThetaOldCoef :=
        mul_le_mul_of_nonneg_left (htf.cap i hi) hP0.le
    _ = d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i := mul_comm _ _

/-- The budget for the angle box: `psiTolA ≤ 1` and the angle window fits below `psiCap`. -/
structure PsiCapBudget (d : LeafData) : Prop where
  /-- The angle tolerance is at most `1`. -/
  tol_le_one : d.cG.box.psiTolA ≤ 1
  /-- The angle window fits below `psiCap`. -/
  cap : (1 + d.cG.box.psiTolA) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤ d.cG.box.psiCap

/-- In the assumed growth boxes, `|psi| ≤ psiCap`. -/
private theorem psi_item_box_of (d : LeafData) (hst : GenStanding d) (hpc : PsiCapBudget d)
    {x : StageState (d.j + 1)} (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed x) :
    |x.psi| ≤ d.cG.box.psiCap := by
  have hj := hst.one_le
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hass
  obtain ⟨-, -, -, -, -, -, -, -, hpsi, -, -⟩ := hass
  have hs0 : 0 < sOne (Frozen.ofStage d.cG.cap d.pd d.j) :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos _
  have hlo : 0 ≤ (1 - d.cG.box.psiTolA) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) :=
    mul_nonneg (by linarith [hpc.tol_le_one]) hs0.le
  rw [abs_of_nonneg (hlo.trans hpsi.1)]
  exact hpsi.2.trans hpc.cap

/-- Along a growth run, the gradient amplitude of the layer under the newest is at least
`(1 - aPrevR) sigma (j - 1)^2`. -/
theorem Aprev_floor_of (d : LeafData) (hst : GenStanding d) (hbud : AratioPrevBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    (1 - d.cG.box.aPrevR) * Readout.sigma d.pd (d.j - 1) ^ 2 ≤
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) := by
  have hj := hst.one_le
  have h := (ampRatioPrev_window_of d hst hbud hrun ht).1
  unfold ampRatio at h
  have e : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = Readout.sigma d.pd (d.j - 1) :=
    rfl
  rw [e] at h
  have hσ : 0 < Readout.sigma d.pd (d.j - 1) := by
    have := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos (prevIdx d.j)
      (by simp [prevIdx]; omega)
    rw [e] at this; exact this
  exact (le_div_iff₀ (by positivity)).1 h

/-- The budget for the compact set: the older vorticity bound and `1` fit below their caps. -/
structure CompactBudget (d : LeafData) : Prop where
  /-- The older vorticity bound is at most `OmOldCoef`. -/
  omOld : omOldAbs d.cG ≤ d.cG.cap.OmOldCoef
  /-- `ThetaOldCoef ≥ 1`. -/
  thetaOld : 1 ≤ d.cG.cap.ThetaOldCoef

/-- Along a growth solution from the planted state, every flow map keeps determinant `1`. -/
theorem det_eq_one_of (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (i : Fin (d.j + 1)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, Mat2.det ((x t).M i) = 1 := by
  have hj := hst.one_le
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hdet0 : Mat2.det ((Readout.stageSetup d.pd d.j).x0.M i) = 1 := by
    have key : ∀ j' : ℕ, j' = n + 1 → ∀ i' : Fin (j' + 1),
        Mat2.det ((Readout.stageSetup d.pd j').x0.M i') = 1 := by
      intro j' h i'; subst h
      by_cases hi : i'.val ≤ n
      · exact pf.det_one i' hi
      · have : i' = Fin.last (n + 1) := by grind
        rw [this]; exact pf.top_det
    exact key d.j hn i
  intro t ht
  rw [Along.det_M_const hx i t ht, hx0, hdet0]

/-- Recovery of the compact set: under all budgets, along a growth run every state lies in
`growthC`. -/
theorem compact_of (d : LeafData) (hst : GenStanding d) (hcpb : CompactBudget d)
    (hcb : ChartBudget d) (hzb : ZetaBudget d) (hpc : PsiCapBudget d)
    (hnb : NormBudget d) (htf : ThetaOldBudgetFine d) (htop : TopBudget d)
    {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {ϑlo aFl : ℝ} (hsb : TopSignsBudget d ϑlo aFl)
    (hϑ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ϑlo ≤ relTilt (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j))
    (hAfl : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      aFl * Readout.sigma d.pd (d.j - 1) ^ 2 ≤
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j))
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    x t ∈ growthC d.cG d.pd d.j := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have htb : OldAmpConsts d := oldAmpConsts_of d hst
  have hts : TopSigns d c x := topSigns_of d hst hcb htb hsb hrun hϑ hAfl
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → Readings.zeta (Readout.stageSetup d.pd j').P
        (Readout.stageSetup d.pd j').x0 (prevIdx j') 0 = 0 := by
      intro j' h; subst h; exact pf.land_zeta1
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (prevIdx d.j) = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → (Readout.stageSetup d.pd j').x0.Omega (prevIdx j') = 0 := by
      intro j' h; subst h; exact pf.land_Omega
    exact key d.j hn
  have hP0 : 0 < Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) := by
    have key : ∀ j' : ℕ, j' = n + 1 →
        0 < Readings.Pamp (Readout.stageSetup d.pd j').x0 (prevIdx j') := by
      intro j' h; subst h; exact pf.P_pos _ (by simp [prevIdx])
    exact key d.j hn
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
  have hζ2prev : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
    intro s hs
    have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
    exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
  have hΩprev := GrowthExact.Omega_prev_eq_zero hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
    (by rw [hx0]; exact hΩ0) t ht
  have hΘprev := GrowthExact.Theta_prev_const hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
    (by rw [hx0]; exact hΩ0) t ht
  rw [hx0] at hΘprev
  have hassT := hass t ht
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassT
  obtain ⟨-, htilt, -, -, hchi, -, -, -, -, hold, -⟩ := hassT
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  have hzeta : ∀ i : Fin (d.j + 1),
      d.cG.box.lenLoC ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤ d.cG.box.lenHiC ∧
      d.cG.box.z2C ≤ Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i 1 := by
    intro i
    by_cases hi : i ≤ prevIdx d.j
    · exact zeta_items_below_of d hst hcb hzb hc hrun i hi ht
    · have hieq : i = Fin.last d.j := by
        apply Fin.ext; have := hi; simp [Fin.le_def, prevIdx] at this ⊢; omega
      subst hieq
      refine ⟨hzb.topLo.trans hchi.1, hchi.2.trans hzb.topHi, ?_⟩
      have h2 : 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 1 := by
        have h := (hx.mem t ht (Fin.last d.j)).2.2 (by simp)
        exact lt_of_le_of_lt hth0.z2 h
      have hcos := zeta2_ge_norm_mul_cos (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) h2
        (abs_le.2 htilt) hzb.topTilt
      refine hzb.topZ2.trans (le_trans ?_ hcos)
      exact mul_le_mul_of_nonneg_right hchi.1 (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hzb.topTilt, (abs_nonneg _).trans (abs_le.2 htilt)],
          hzb.topTilt.le⟩)
  refine ⟨psi_item_box_of d hst hpc (hass t ht),
    fun i ↦ ⟨det_eq_one_of d hst hx hx0 i t ht,
      normM_item_of d hst hcb hzb hnb hc hrun i ht, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← cotrans_eq_adjT (det_eq_one_of d hst hx hx0 i t ht)]
    exact (hzeta i).1
  · rw [← cotrans_eq_adjT (det_eq_one_of d hst hx hx0 i t ht)]
    exact (hzeta i).2.1
  · rw [← cotrans_eq_adjT (det_eq_one_of d hst hx hx0 i t ht)]
    exact ⟨hzb.eighth_le_z2C.trans (hzeta i).2.2, fun _ ↦ (hzeta i).2.2⟩
  · rcases lt_trichotomy i (prevIdx d.j) with hi | hi | hi
    · exact thetaOld_item_fine_of d hst hcb htb htf hc hrun i hi ht
    · subst hi
      have hcap : (Frozen.ofStage d.cG.cap d.pd d.j).ThetaCap (prevIdx d.j) =
          d.cG.cap.ThetaOldCoef * Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) := by
        simp only [Frozen.ofStage, prevIdx]
        rw [ite_eq_right (by omega)]
      rw [hcap]
      have hΘ' : (x t).Theta (prevIdx d.j) = (Readout.stageSetup d.pd d.j).x0.Theta (prevIdx d.j) :=
        hΘprev
      have hneg : (Readout.stageSetup d.pd d.j).x0.Theta (prevIdx d.j) ≤ 0 := by
        have : 0 < -((Readout.stageSetup d.pd d.j).x0.Theta (prevIdx d.j)) := hP0
        linarith
      have hP : |(x t).Theta (prevIdx d.j)| =
          Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) := by
        rw [hΘ']
        exact abs_of_nonpos hneg
      rw [hP]
      nlinarith [hcpb.thetaOld, hP0]
    · have : i = Fin.last d.j := by
        apply Fin.ext; have := hi; simp [Fin.lt_def, prevIdx] at this ⊢; omega
      subst this
      exact (top_items_of d hst htb htop hc hrun hts ht).1
  · rcases lt_trichotomy i (prevIdx d.j) with hi | hi | hi
    · have hk2 : i.val + 2 ≤ d.j := by
        have := hi; simp [Fin.lt_def, prevIdx] at this; omega
      have hcap : (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap i =
          d.cG.cap.OmOldCoef * Readout.sigma d.pd i.val := by
        simp only [Frozen.ofStage]
        rw [ite_eq_right (by omega)]
      rw [hcap]
      have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig i := hσpos i (by omega)
      exact (abs_Omega_old_le hσ (hold i hk2).1).trans
        (mul_le_mul_of_nonneg_right hcpb.omOld hσ.le)
    · subst hi
      have hcap : (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (prevIdx d.j) =
          d.cG.cap.OmOldCoef * Readout.sigma d.pd (d.j - 1) := by
        simp only [Frozen.ofStage, prevIdx]
        rw [ite_eq_right (by omega)]
      have hΩ' : (x t).Omega (prevIdx d.j) = 0 := hΩprev
      rw [hcap, hΩ', abs_zero]
      have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) :=
        hσpos _ (by simp [prevIdx]; omega)
      have hO : 0 ≤ d.cG.cap.OmOldCoef :=
        le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) hcpb.omOld
      exact mul_nonneg hO hσ.le
    · have : i = Fin.last d.j := by
        apply Fin.ext; have := hi; simp [Fin.lt_def, prevIdx] at this ⊢; omega
      subst this
      exact (top_items_of d hst htb htop hc hrun hts ht).2

/-- Along a growth run with nonnegative older vorticities, `rho` of the layer under the newest is
nondecreasing. -/
theorem rhoPrev_monotone_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hOmLo : 0 ≤ d.cG.box.OmOldLoA) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    MonotoneOn (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j))
      (Icc (Readout.stageSetup d.pd d.j).tin c) := by
  have ⟨hx, _, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth0.len)
  refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (Along.continuousOn_rho hx (prevIdx d.j) hζ)
    (fun s hs ↦ Along.hasDerivAt_rho_ehat hx hs (prevIdx d.j) (hζ s (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ ?_)
  have hsI := Ioo_subset_Icc_self hs
  have hassS := hass s hsI
  have hassS' := hassS
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS'
  obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS'
  have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
  refine OldStrainState.rhoSum_nonneg d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
    (prevIdx d.j)
    (zeta2_pos_of d hst hcb hrun (prevIdx d.j) le_rfl s hsI)
    (fun k hk ↦ zeta2_pos_of d hst hcb hrun k hk.le s hsI)
    (fun k _ ↦ (eta_mem_unit hst.hP _).1) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega
    have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
    exact le_trans (mul_nonneg hOmLo hσ.le) (hold k hk2).1.1
  · have hθ := thetaIdx_prev_window_of d hst hcb hassS k hk.le
    refine ⟨hθ.1, ?_⟩
    have hassP := hassS
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassP
    obtain ⟨hprev, -⟩ := hassP
    have := hcb.tilt_lt k hk.le
    have habs := hθ.2
    rw [abs_of_nonneg hθ.1] at habs
    linarith

end AffineCore.Skeleton.StageAux.RecoverGParent
