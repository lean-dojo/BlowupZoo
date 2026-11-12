/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

public import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems
import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactTopFrameAux
import AffineCore.Skeleton.Framework.StageAux.SteerSlopeAlong
import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7

/-!
# Recovering the compact set of the steer

`steerCompact_of`: in standing, given a `SteerCompactBudget` and the residual facts
`SteerCompactResidual` (flow map norms and slope bounds along the run), every steer run that stays
in the assumed boxes stays in the compact set of the steer boxes. The older covector lengths are
controlled by their total `rho` drift over growth, blend and steer, `oldDriftTot`, under the budget
`OldLenBudget` (`oldLen_of`), and the vorticities of all layers by `omega_bounds_steer`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverSCompactGlue

open Protocol Protocol.StageSetup BoxesGeneric Leaves SteerCharts SteerBoxesState
open RecoverSCompactItems RecoverSChiWGlue

/-- The budget for the compact set of the steer: a slope bound `S`, a positive target and the
inequalities between the steer bands and the compact caps. -/
structure SteerCompactBudget (d : LeafData) where

  /-- The bound on the slope of the newest layer along the steer run. -/
  S : ℝ
  /-- The bound on the absolute top slope is nonnegative. -/
  S_nonneg : 0 ≤ S
  /-- The stage target amplitude is positive. -/
  target_pos : 0 < (Readout.stageSetup d.pd d.j).inp.target
  /-- The initial-stage tilt is nonnegative. -/
  sStar_nonneg : 0 ≤ sStarAt d.pd
  /-- All clock scales with `i+1 ≤ j` are positive. -/
  sig_pos : ∀ i : ℕ, i + 1 ≤ d.j → 0 < sigAt d.pd i
  /-- Every planted layer has positive frequency scale. -/
  Nlay_pos : ∀ i : Fin (d.j + 1), 0 < (Readout.stageSetup d.pd d.j).P.Nlay i
  /-- The assumed relative angle tolerance is nonnegative. -/
  psiTol_nonneg : 0 ≤ d.cS.psiTolA
  /-- The assumed relative angle tolerance is at most one. -/
  psiTol_le : d.cS.psiTolA ≤ 1
  /-- The assumed angle ceiling fits within the compact absolute angle cap. -/
  psi_cap : (1 + d.cS.psiTolA) * sStarAt d.pd ≤ d.cS.conf.psiMax
  /-- The assumed lower amplitude-to-target ratio is positive. -/
  pTopLoA_pos : 0 < d.cS.pTopLoA
  /-- The assumed previous-layer gradient-ratio tolerance is strictly below one. -/
  aPrevTolA_lt : d.cS.carried.aPrevTolA < 1
  /-- The assumed older-layer gradient-ratio tolerance is strictly below one. -/
  aOldTolA_lt : d.cS.carried.aOldTolA < 1
  /-- The carried older-vorticity bounds fit inside the compact normalized vorticity cap. -/
  omOld_cap : OldStrainSteer.omOldMax d.cS.carried ≤ d.cS.conf.omegaK
  /-- Both assumed previous-layer vorticity edges fit inside the compact normalized cap. -/
  omPrev_cap : max |d.cS.omPrevLoA| |d.cS.omPrevHiA| ≤ d.cS.conf.omegaK
  /-- The top slope bound times the amplitude ceiling fits inside the compact top vorticity cap. -/
  omTop_cap : S * (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) ≤
    d.cS.conf.omTopK * (Readout.stageSetup d.pd d.j).inp.Nlay *
      (Readout.stageSetup d.pd d.j).inp.target / sigAt d.pd (d.j - 1)
  /-- The assumed top amplitude ratio fits inside the compact top amplitude multiplier. -/
  thetaTop_cap : d.cS.pTopHiA ≤ d.cS.conf.thetaTopK
  /-- The previous-layer gradient-ratio ceiling and drifted length floor imply the compact
  amplitude cap. -/
  thetaPrev_cap : (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 /
      ((Readout.stageSetup d.pd d.j).P.Nlay (prevIdx d.j) * (d.C.lenLo *
        Real.exp (-d.cS.carried.rhoDriftPrevA))) ≤ d.cS.conf.thetaMax
  /-- For every older layer, the gradient-ratio ceiling and compact length floor imply the
  compact amplitude cap. -/
  thetaOld_cap : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
    (1 + d.cS.carried.aOldTolA) * sigAt d.pd i ^ 2 /
      ((Readout.stageSetup d.pd d.j).P.Nlay i * d.cS.conf.lenLo) ≤ d.cS.conf.thetaMax
  /-- The compact length floor lies below the assumed top length floor. -/
  lenTop_lo : d.cS.conf.lenLo ≤ d.cS.lenLoA
  /-- The assumed top length ceiling lies below the compact ceiling. -/
  lenTop_hi : d.cS.lenHiA ≤ d.cS.conf.lenHi
  /-- The previous layer's drifted length floor exceeds the compact floor. -/
  lenPrev_lo : d.cS.conf.lenLo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA)
  /-- The previous layer's drifted length ceiling lies below the compact ceiling. -/
  lenPrev_hi : d.C.lenHi * Real.exp d.cS.carried.rhoDriftPrevA ≤ d.cS.conf.lenHi
  /-- The compact covector-length floor is positive. -/
  conf_lenLo_pos : 0 < d.cS.conf.lenLo
  /-- The compact vertical-component floor is at least one eighth. -/
  eighth_le_z2Lo : (1 / 8 : ℝ) ≤ d.cS.conf.z2Lo
  /-- The hypothesis covector-length floor is positive. -/
  C_lenLo_pos : 0 < d.C.lenLo
  /-- The assumed top tilt bound, combining steering and tilt scales, is at most `π`. -/
  phiTop_le_pi :
    d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j ≤ Real.pi
  /-- The assumed previous-layer tilt bound at the steering scale is at most `π`. -/
  phiPrev_le_pi : d.cS.phiPrevA * varpiAt d.pd d.j ≤ Real.pi
  /-- The assumed top length floor and tilt bound imply the compact vertical-component floor. -/
  z2Top_cap : d.cS.conf.z2Lo ≤ d.cS.lenLoA *
    Real.cos (d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j)
  /-- The previous layer's drifted length floor and assumed tilt bound imply the compact
  vertical floor. -/
  z2Prev_cap : d.cS.conf.z2Lo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA) *
    Real.cos (d.cS.phiPrevA * varpiAt d.pd d.j)

/-- The residual facts along a steer run: every flow map norm is at most `frameK / tiltScale` and
the slope of the newest layer is bounded by `S`. -/
structure SteerCompactResidual (d : LeafData) (S : ℝ) {c : ℝ} (x : ℝ → StageState (d.j + 1)) :
    Prop where
  /-- Throughout the closed steer interval `[t1,c]`, each flow map has norm at most `frameK`
  divided by its tilt scale. -/
  frame : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
    ‖(x t).M i‖ ≤ d.cS.conf.frameK / tiltScaleAt d.pd i
  /-- Throughout `[t1,c]`, the absolute slope of the newest layer is at most `S`. -/
  slope : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
    |Readings.slope (x t) (Fin.last d.j)| ≤ S
  /-- Throughout `[t1,c]`, layers strictly below the previous layer satisfy both compact length
  bounds and the vertical floor. -/
  oldLen : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
    i.val + 1 < d.j →
      d.cS.conf.lenLo ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤ d.cS.conf.lenHi ∧
      d.cS.conf.z2Lo ≤ Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i 1

/-- The tilt bound between layers `l` and `i` from the assumed older tilt band of the steer. -/
@[expose]
def tiltBetweenS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (l i : Fin (j + 1)) : ℝ :=
  ∑ l' : Fin (j + 1), if l < l' ∧ l' ≤ i then c.carried.vthOldHiA * tiltScaleAt pd l' else 0

/-- The tilt bound between layers `l` and `i` from the recovered older tilt band of the blend. -/
@[expose]
def tiltBetweenBR (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (l i : Fin (j + 1)) : ℝ :=
  ∑ l' : Fin (j + 1), if l < l' ∧ l' ≤ i then c.carried.vthOldHiR * tiltScaleAt pd l' else 0

/-- The bound on the rate of `rho` of layer `i` during the steer. -/
@[expose] def rhoRateS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if l < i then
    OldStrainSteer.omOldMax c.carried * |sigAt pd l| * tiltBetweenS c pd j l i else 0

/-- The bound on the rate of `rho` of layer `i` during the blend, from the recovered blend bands. -/
@[expose] def rhoRateBR (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if l < i then
    max |c.carried.omOldLoR| |c.carried.omOldHiR| * |sigAt pd l| * tiltBetweenBR c pd j l i else 0

/-- In the assumed steer boxes, the angle between older layers `l ≤ i` is at most `tiltBetweenS`. -/
private theorem abs_thetaIdx_le_of_steerAssumed {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hvlo : 0 ≤ c.carried.vthOldLoA) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (l i : Fin (j + 1))
    (hli : l ≤ i) (hi : i.val < j) :
    |OldStrainState.thetaIdx (setupAt pd j).P y l i| ≤ tiltBetweenS c pd j l i := by
  refine (OldStrainState.abs_thetaIdx_le (setupAt pd j).P y l i hli
    (hi := fun l' ↦ c.carried.vthOldHiA * tiltScaleAt pd l') ?_).2
  intro l' hll' hl'i
  have hl'0 : 0 < l'.val := lt_of_le_of_lt (Nat.zero_le _) hll'
  have hl'j : l'.val < j := by have := Fin.le_def.1 hl'i; omega
  have hmem := spec_varthetaAll_mem_steer c pd j ⟨l'.val, hl'j⟩
  have hb := bound_of_inAssumed_steer hA hmem
  have hcast : (⟨l'.val, hl'j⟩ : Fin j).castSucc = l' := Fin.ext rfl
  simp only [specVarthetaAll, hcast] at hb
  rw [relTilt_eq_varthetaIdx _ y l' hl'0]
  exact ⟨le_trans (mul_nonneg hvlo (hs l'.val (by omega))) hb.1, hb.2⟩

/-- In the recovered blend boxes, the angle between older layers `l ≤ i` is at most
`tiltBetweenBR`. -/
private theorem abs_thetaIdx_le_of_blendRecovered {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hvlo : 0 ≤ c.carried.vthOldLoR) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hR : (blendBoxes c pd j).InRecovered y) (l i : Fin (j + 1))
    (hli : l ≤ i) (hi : i.val < j) :
    |OldStrainState.thetaIdx (setupAt pd j).P y l i| ≤ tiltBetweenBR c pd j l i := by
  refine (OldStrainState.abs_thetaIdx_le (setupAt pd j).P y l i hli
    (hi := fun l' ↦ c.carried.vthOldHiR * tiltScaleAt pd l') ?_).2
  intro l' hll' hl'i
  have hl'0 : 0 < l'.val := lt_of_le_of_lt (Nat.zero_le _) hll'
  have hl'j : l'.val < j := by have := Fin.le_def.1 hl'i; omega
  have hmem := spec_varthetaAll_mem_blend c pd j ⟨l'.val, hl'j⟩
  have hb := bound_of_inRecovered_blend hR hmem
  have hcast : (⟨l'.val, hl'j⟩ : Fin j).castSucc = l' := Fin.ext rfl
  simp only [specVarthetaAll, hcast] at hb
  rw [relTilt_eq_varthetaIdx _ y l' hl'0]
  exact ⟨le_trans (mul_nonneg hvlo (hs l'.val (by omega))) hb.1, hb.2⟩

/-- In the recovered blend boxes, each older vorticity is at most the recovered band times its
scale. -/
private theorem abs_OmegaOld_le_blendRecovered {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hR : (blendBoxes c pd j).InRecovered y) (i : Fin (j - 1)) :
    |y.Omega ⟨i.val, by omega⟩| ≤ max |c.carried.omOldLoR| |c.carried.omOldHiR| * |sigAt pd i| := by
  have hb := bound_of_inRecovered_blend hR (spec_OmegaOld_mem_blend c pd j i)
  simp only [spec_OmegaOld] at hb
  rw [abs_le]
  have h1 : |c.carried.omOldLoR * sigAt pd i| ≤
      max |c.carried.omOldLoR| |c.carried.omOldHiR| * |sigAt pd i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h2 : |c.carried.omOldHiR * sigAt pd i| ≤
      max |c.carried.omOldLoR| |c.carried.omOldHiR| * |sigAt pd i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  constructor
  · linarith [hb.1, neg_abs_le (c.carried.omOldLoR * sigAt pd i)]
  · linarith [hb.2, le_abs_self (c.carried.omOldHiR * sigAt pd i)]

/-- In standing, along a steer segment in the assumed boxes, `rho` of an older layer drifts by at
most `rhoRateS (t - a)`. -/
private theorem rhoDrift_old_steer_segment (d : LeafData) (hst : GenStanding d)
    {u : ℝ → StageState (d.j + 1) → ℝ} {a b : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P u)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) a b x)
    (hA : ∀ s ∈ Icc a b, (steerBoxes d.cS d.pd d.j).InAssumed (x s))
    (hch : ∀ s ∈ Icc a b, ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1)
    (i : Fin (d.j + 1)) (hi : i.val + 1 < d.j) {t : ℝ} (ht : t ∈ Icc a b) :
    |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) i -
        Readings.rho (Readout.stageSetup d.pd d.j).P (x a) i| ≤
      rhoRateS d.cS d.pd d.j i * (t - a) := by
  have hth := hst.thNonneg
  have hpf := steerProfileFacts_of_standing d hst
  have hcb := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  have hz : ∀ s ∈ Icc a b, Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i ≠ 0 := fun s hs ↦
    norm_pos_iff.1 (hth.len.trans_lt (hx.mem s hs i).2.1)
  have h := RecoverGParentCore.rho_drift_abs_le_along hx i hz
    (fun s hs ↦ hch s (Ioo_subset_Icc_self hs) i)
    (fun s hs k _ ↦ hch s (Ioo_subset_Icc_self hs) k) (Wb := fun _ ↦ 1)
    (B := fun l ↦ OldStrainSteer.omOldMax d.cS.carried * |sigAt d.pd l|)
    (Θ := fun l ↦ tiltBetweenS d.cS d.pd d.j l i)
    (fun s _ k _ ↦ by
      obtain ⟨h0, h1⟩ := hpf.eta_range ((Readout.stageSetup d.pd d.j).P.Gam k *
        (s - (Readout.stageSetup d.pd d.j).P.tin k))
      show |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| ≤ 1
      unfold Readings.ramp; rw [abs_of_nonneg h0]; exact h1)
    (fun s hs k hk ↦ by
      have hkj : k.val < d.j - 1 := by have := Fin.lt_def.1 hk; omega
      have := OldStrainSteer.abs_OmegaOld_le (hA s (Ioo_subset_Icc_self hs)) ⟨k.val, hkj⟩
      have hfin : (⟨(⟨k.val, hkj⟩ : Fin (d.j - 1)).val, by omega⟩ : Fin (d.j + 1)) = k :=
        Fin.ext rfl
      rw [hfin] at this; exact this)
    (fun s hs k hk ↦ abs_thetaIdx_le_of_steerAssumed hcb.vthOldLo_nonneg hcb.scale_nonneg
      (hA s (Ioo_subset_Icc_self hs)) k i hk.le (by omega)) ht
  refine h.trans (le_of_eq ?_)
  unfold rhoRateS
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- In standing, along a blend segment in the recovered boxes, `rho` of an older layer drifts by at
most `rhoRateBR (t - a)`. -/
private theorem rhoDrift_old_blend_segment (d : LeafData) (hst : GenStanding d)
    {u : ℝ → StageState (d.j + 1) → ℝ} {a b : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P u)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) a b x)
    (hR : ∀ s ∈ Icc a b, (blendBoxes d.cB d.pd d.j).InRecovered (x s))
    (hch : ∀ s ∈ Icc a b, ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1)
    (i : Fin (d.j + 1)) (hi : i.val + 1 < d.j) {t : ℝ} (ht : t ∈ Icc a b) :
    |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) i -
        Readings.rho (Readout.stageSetup d.pd d.j).P (x a) i| ≤
      rhoRateBR d.cB d.pd d.j i * (t - a) := by
  have hth := hst.thNonneg
  have hpf := steerProfileFacts_of_standing d hst
  have hcb := ChartBudgetsOfStanding.blendChartBudgetR_of_standing d hst
  have hz : ∀ s ∈ Icc a b, Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i ≠ 0 := fun s hs ↦
    norm_pos_iff.1 (hth.len.trans_lt (hx.mem s hs i).2.1)
  have h := RecoverGParentCore.rho_drift_abs_le_along hx i hz
    (fun s hs ↦ hch s (Ioo_subset_Icc_self hs) i)
    (fun s hs k _ ↦ hch s (Ioo_subset_Icc_self hs) k) (Wb := fun _ ↦ 1)
    (B := fun l ↦ max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| * |sigAt d.pd l|)
    (Θ := fun l ↦ tiltBetweenBR d.cB d.pd d.j l i)
    (fun s _ k _ ↦ by
      obtain ⟨h0, h1⟩ := hpf.eta_range ((Readout.stageSetup d.pd d.j).P.Gam k *
        (s - (Readout.stageSetup d.pd d.j).P.tin k))
      show |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k| ≤ 1
      unfold Readings.ramp; rw [abs_of_nonneg h0]; exact h1)
    (fun s hs k hk ↦ by
      have hkj : k.val < d.j - 1 := by have := Fin.lt_def.1 hk; omega
      have := abs_OmegaOld_le_blendRecovered (hR s (Ioo_subset_Icc_self hs)) ⟨k.val, hkj⟩
      have hfin : (⟨(⟨k.val, hkj⟩ : Fin (d.j - 1)).val, by omega⟩ : Fin (d.j + 1)) = k :=
        Fin.ext rfl
      rw [hfin] at this; exact this)
    (fun s hs k hk ↦ abs_thetaIdx_le_of_blendRecovered hcb.vthOldLo_nonneg hcb.scale_nonneg
      (hR s (Ioo_subset_Icc_self hs)) k i hk.le (by omega)) ht
  refine h.trans (le_of_eq ?_)
  unfold rhoRateBR
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- In standing, the planted covector of the layer below the newest has length in
`[lenLo, lenHi]`. -/
theorem zeta_prev_x0_window (d : LeafData) (hst : GenStanding d) :
    d.C.lenLo ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j)‖ ∧
    ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j)‖ ≤ d.C.lenHi := by
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have pf := RecoverBCompactTopFrameAux.rbc_a_plantingFacts d hst
  rw [hj'] at pf ⊢
  exact pf.zeta_len ⟨j', by omega⟩ (by simp)

/-- The total drift allowance of `rho` of an older layer over growth, blend and steer. -/
@[expose] def oldDriftTot (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  GrowthRates.rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon +
    rhoRateBR d.cB d.pd d.j i * (1 / (Readout.stageSetup d.pd d.j).inp.Gam) +
    rhoRateS d.cS d.pd d.j i *
      ((Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam)

/-- The budget for the older covector lengths: drifted planted bounds inside the compact caps
`[lenLo, lenHi]` and a vertical component above `z2Lo`. -/
structure OldLenBudget (d : LeafData) : Prop where
  /-- For each layer strictly below the previous layer, exponential log-length drift leaves its
  length above the compact floor. -/
  lo : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
    d.cS.conf.lenLo ≤ d.C.lenLo * Real.exp (-oldDriftTot d i)
  /-- For each layer strictly below the previous layer, exponential log-length drift keeps its
  length below the compact ceiling. -/
  hi : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
    d.C.lenHi * Real.exp (oldDriftTot d i) ≤ d.cS.conf.lenHi
  /-- The previous-layer tilt bound plus the intervening relative tilts is at most `π` for every
  older layer. -/
  tilt_le_pi : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
    d.cS.phiPrevA * varpiAt d.pd d.j + tiltBetweenS d.cS d.pd d.j i (prevIdx d.j) ≤ Real.pi
  /-- The drifted length floor times the cosine of the accumulated tilt bound exceeds the
  compact vertical floor. -/
  z2 : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
    d.cS.conf.z2Lo ≤ d.C.lenLo * Real.exp (-oldDriftTot d i) *
      Real.cos (d.cS.phiPrevA * varpiAt d.pd d.j + tiltBetweenS d.cS d.pd d.j i (prevIdx d.j))
  /-- The hypothesis covector-length floor is positive. -/
  lenLo_pos : 0 < d.C.lenLo
  /-- Every layer's growth log-length drift rate is nonnegative. -/
  rateG_nonneg : ∀ i : Fin (d.j + 1), 0 ≤ GrowthRates.rhoRateAt d.cG d.pd d.j i
  /-- Every layer's recovered blend log-length drift rate is nonnegative. -/
  rateBR_nonneg : ∀ i : Fin (d.j + 1), 0 ≤ rhoRateBR d.cB d.pd d.j i
  /-- Every layer's steer log-length drift rate is nonnegative. -/
  rateS_nonneg : ∀ i : Fin (d.j + 1), 0 ≤ rhoRateS d.cS d.pd d.j i

/-- In standing, every planted covector below the newest has length in `[lenLo, lenHi]`. -/
private theorem zeta_x0_window_gen (d : LeafData) (hst : GenStanding d) (j : ℕ) (hj : d.j = j)
    (i : Fin (j + 1)) (hi : i.val + 1 ≤ j) :
    d.C.lenLo ≤ ‖Readings.zeta (Readout.stageSetup d.pd j).P (Readout.stageSetup d.pd j).x0 i‖ ∧
    ‖Readings.zeta (Readout.stageSetup d.pd j).P (Readout.stageSetup d.pd j).x0 i‖ ≤ d.C.lenHi := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have := hst.one_le; omega⟩
  have pf := RecoverBCompactTopFrameAux.rbc_a_plantingFacts d hst
  rw [hj] at pf
  exact pf.zeta_len i (by simpa using hi)

/-- In standing with the budget, along a steer run every older covector keeps its length in the
compact caps and its vertical component above `z2Lo`. -/
theorem oldLen_of (d : LeafData) (hst : GenStanding d) (OB : OldLenBudget d)
    (hP : GenPreSteerPath d)
    {l c : ℝ} (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
      i.val + 1 < d.j →
        d.cS.conf.lenLo ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i‖ ≤ d.cS.conf.lenHi ∧
        d.cS.conf.z2Lo ≤ Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) i 1 := by
  have ⟨hx, h0x, hass⟩ := hR
  have ⟨hG, hgsol, hpre, hpsol, hB⟩ := hP
  have hj := hst.one_le
  have hth := hst.thNonneg
  set S := Readout.stageSetup d.pd d.j
  obtain ⟨hΓ, _, _, _, _, hblendEq, _⟩ := clocks_of_standing d hst
  have hta := ta_mem_of_standing d hst
  have hta1 : S.ta d.pd.pr d.pd.th ≤ S.t1 d.pd.pr d.pd.th := by
    have : 0 ≤ 1 / S.inp.Gam := by positivity
    linarith [hblendEq]
  have hG' := hst.hcGeq
  have hcbG := RecoverGTop.chartBudget_ofLetters d hst (by rw [hG']; rfl) (by rw [hG']; rfl)
    (by rw [hG']; rfl) hst.hCdef
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  have hpreC :=
    charts_along_preSteer d hst hcbG
        (ChartBudgetsOfStanding.blendChartBudgetR_of_standing d hst) hP hta
    hta1
  have hC := charts_along_steer d hst hcbS hR (hpreC (S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩)
  have hIn : ∀ s ∈ Icc (S.t1 d.pd.pr d.pd.th) c, (steerBoxes d.cS d.pd d.j).InAssumed (x s) := by
    intro s hs; have h := hass s hs; rwa [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
  have hBR : ∀ s ∈ Icc (S.ta d.pd.pr d.pd.th) (S.t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered (S.preSteer d.pd.pr d.pd.th s) := by
    intro s hs; have h :=
      hB s hs; rwa [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
  intro t ht i hi
  have hip : i ≤ prevIdx d.j := by simp [Fin.le_def, prevIdx]; omega
  have hx' : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta S.P
      (StageField.control d.pd.pr S.P S.clock (S.frozenAt d.pd.pr d.pd.th l))) (S.U d.pd.th)
      (S.t1 d.pd.pr d.pd.th) c x := hx
  have hp' : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta S.P
      (StageField.control d.pd.pr S.P S.clock (S.frozenWith d.pd.pr d.pd.th 0 0 0))) (S.U d.pd.th)
      (S.ta d.pd.pr d.pd.th) (S.t1 d.pd.pr d.pd.th) (S.preSteer d.pd.pr d.pd.th) :=
    hpsol.mono hta.1 le_rfl
  have d3 := rhoDrift_old_steer_segment d hst hx' hIn hC i hi ht
  have d2 := rhoDrift_old_blend_segment d hst hp' hBR hpreC i hi
    (t := S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩
  have d1 := RecoverGParent.rhoDriftAt_abs_le_of d hst hcbG ⟨hgsol.mono le_rfl hta.2, ODE.flow_self,
    fun s hs ↦ RecoverGTop.gAssumed_of_gRecovered d hst (hG s ⟨hs.1, hs.2.trans hta.2⟩)⟩ i hip
    (t := S.ta d.pd.pr d.pd.th) ⟨hta.1, le_rfl⟩
  rw [h0x] at d3
  rw [hpre ⟨hta.1, le_rfl⟩] at d2
  have hel1 : S.ta d.pd.pr d.pd.th - S.tin ≤ S.inp.horizon := by
    have : S.thor = S.tin + S.inp.horizon := rfl
    linarith [hta.2]
  have hel2 : S.t1 d.pd.pr d.pd.th - S.ta d.pd.pr d.pd.th = 1 / S.inp.Gam := by linarith [hblendEq]
  have hel3 : t - S.t1 d.pd.pr d.pd.th ≤ S.inp.steerLen / S.inp.Gam := by
    have : S.tb d.pd.pr d.pd.th = S.t1 d.pd.pr d.pd.th + S.inp.steerLen / S.inp.Gam := rfl
    linarith [ht.2, hc.2]
  have htot : |Readings.rho S.P (x t) i - Readings.rho S.P S.x0 i| ≤ oldDriftTot d i := by
    have tri : |Readings.rho S.P (x t) i - Readings.rho S.P S.x0 i| ≤
        |Readings.rho S.P (x t) i -
          Readings.rho S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) i| +
        |Readings.rho S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) i -
          Readings.rho S.P (S.virtualGrowth d.pd.pr d.pd.th (S.ta d.pd.pr d.pd.th)) i| +
        |Readings.rho S.P (S.virtualGrowth d.pd.pr d.pd.th (S.ta d.pd.pr d.pd.th)) i -
          Readings.rho S.P S.x0 i| := by
      have := abs_sub_le (Readings.rho S.P (x t) i)
        (Readings.rho S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) i)
        (Readings.rho S.P S.x0 i)
      have := abs_sub_le (Readings.rho S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) i)
        (Readings.rho S.P (S.virtualGrowth d.pd.pr d.pd.th (S.ta d.pd.pr d.pd.th)) i)
        (Readings.rho S.P S.x0 i)
      linarith
    have b1 := mul_le_mul_of_nonneg_left hel1 (OB.rateG_nonneg i)
    have b3 := mul_le_mul_of_nonneg_left hel3 (OB.rateS_nonneg i)
    unfold oldDriftTot
    rw [hel2] at d2
    linarith [d1, d2, d3, tri, b1, b3]
  obtain ⟨hd1, hd2⟩ := abs_le.1 htot
  have hζt : Readings.zeta S.P (x t) i ≠ 0 := norm_pos_iff.1 (hth.len.trans_lt (hx.mem t ht i).2.1)
  obtain ⟨hp1, hp2⟩ := zeta_x0_window_gen d hst d.j rfl i (by omega)
  have hζ0 : Readings.zeta S.P S.x0 i ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hp1; linarith [OB.lenLo_pos]
  have heqt := RecoverG.Readings.norm_zeta_eq_exp_rho S.P (x t) i hζt
  have heq0 := RecoverG.Readings.norm_zeta_eq_exp_rho S.P S.x0 i hζ0
  have hlo : d.C.lenLo * Real.exp (-oldDriftTot d i) ≤ ‖Readings.zeta S.P (x t) i‖ := by
    rw [heqt]
    calc d.C.lenLo * Real.exp (-oldDriftTot d i)
        ≤ Real.exp (Readings.rho S.P S.x0 i) * Real.exp (-oldDriftTot d i) :=
          mul_le_mul_of_nonneg_right (heq0 ▸ hp1) (Real.exp_pos _).le
      _ = Real.exp (Readings.rho S.P S.x0 i + -oldDriftTot d i) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Readings.rho S.P (x t) i) := Real.exp_le_exp.2 (by linarith)
  have hhi : ‖Readings.zeta S.P (x t) i‖ ≤ d.C.lenHi * Real.exp (oldDriftTot d i) := by
    rw [heqt]
    calc Real.exp (Readings.rho S.P (x t) i)
        ≤ Real.exp (Readings.rho S.P S.x0 i + oldDriftTot d i) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (Readings.rho S.P S.x0 i) * Real.exp (oldDriftTot d i) := Real.exp_add _ _
      _ ≤ d.C.lenHi * Real.exp (oldDriftTot d i) :=
          mul_le_mul_of_nonneg_right (heq0 ▸ hp2) (Real.exp_pos _).le
  refine ⟨(OB.lo i hi).trans hlo, hhi.trans (OB.hi i hi), ?_⟩
  have hA := hIn t ht
  have hφ : |BoxesGrowth.tiltChart S.P (x t) i| ≤
      d.cS.phiPrevA * varpiAt d.pd d.j + tiltBetweenS d.cS d.pd d.j i (prevIdx d.j) := by
    have hprev := bound_of_inAssumed_steer hA (spec_phiPrevS_mem d.cS d.pd d.j)
    have habs : |BoxesGrowth.tiltChart S.P (x t) (prevIdx d.j)| ≤
        d.cS.phiPrevA * varpiAt d.pd d.j := abs_le.2 hprev
    have hθ := abs_thetaIdx_le_of_steerAssumed hcbS.vthOldLo_nonneg hcbS.scale_nonneg hA i
      (prevIdx d.j) hip (by simp [prevIdx]; omega)
    have hdec : BoxesGrowth.tiltChart S.P (x t) i = BoxesGrowth.tiltChart S.P (x t) (prevIdx d.j) -
        OldStrainState.thetaIdx S.P (x t) i (prevIdx d.j) := by
      unfold OldStrainState.thetaIdx; ring
    rw [hdec]
    exact (abs_sub _ _).trans (add_le_add habs hθ)
  have h := zeta2_ge_of_chart S.P (x t) i (hC t ht i) hlo
    (mul_pos OB.lenLo_pos (Real.exp_pos _)).le hφ (OB.tilt_le_pi i hi)
  exact (OB.z2 i hi).trans h

/-- Along a steer run in the assumed boxes, the vorticity of every layer is bounded: older layers by
the old band, the layer below the newest by its band, the newest by `S` times the amplitude
bound. -/
theorem omega_bounds_steer (d : LeafData) (hst : GenStanding d) (B : SteerCompactBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hIn : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      (steerBoxes d.cS d.pd d.j).InAssumed (x s))
    (hslope : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x s) (Fin.last d.j)| ≤ B.S) :
    ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ k : Fin (d.j + 1),
      |(x s).Omega k| ≤
        (if k.val + 1 < d.j then OldStrainSteer.omOldMax d.cS.carried * |sigAt d.pd k|
          else if k.val + 1 = d.j then max |d.cS.omPrevLoA| |d.cS.omPrevHiA| * sigAt d.pd (d.j - 1)
          else B.S * (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target)) := by
  intro s hs k
  have hA := hIn s hs
  rcases Nat.lt_trichotomy (k.val + 1) d.j with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    have h := OldStrainSteer.abs_OmegaOld_le hA ⟨k.val, by omega⟩
    have hfin : (⟨(⟨k.val, (by omega : k.val < d.j - 1)⟩ : Fin (d.j - 1)).val, by omega⟩ :
        Fin (d.j + 1)) = k := Fin.ext rfl
    rw [hfin] at h; exact h
  · rw [ite_eq_right (by omega), ite_eq_left heq]
    have hk : k = prevIdx d.j := Fin.ext (by simp [prevIdx]; omega)
    subst hk
    exact abs_Omega_prev_le hA (TrackLettersOfStanding.sigAt_prev_pos d hst).le
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hk : k = Fin.last d.j := Fin.ext (by have := k.isLt; simp [Fin.val_last]; omega)
    subst hk
    have hΘ := ThetaTop_neg hA B.target_pos B.pTopLoA_pos
    exact abs_Omega_le_of_slope (x s) (Fin.last d.j) hΘ (hslope s hs)
        (PampTop_window hA B.target_pos).2

/-- Recovery of the compact set of the steer: with the budget and the residual facts, a steer run in
the assumed boxes stays in the compact set of the steer boxes. -/
theorem steerCompact_of (d : LeafData) (hst : GenStanding d) (B : SteerCompactBudget d)
    (hP : GenPreSteerPath d) {l c : ℝ} {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    (R : SteerCompactResidual d B.S (c := c) x) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      x t ∈ ((recordOf d).sBoxes d.pd d.j).C := by
  have ⟨hx, h0x, hass⟩ := hR
  have ⟨_, _, _, _, hB⟩ := hP
  have hj := hst.one_le
  have hth := hst.thNonneg
  set S := Readout.stageSetup d.pd d.j
  obtain ⟨hΓ, _, _, _, _, hblendEq, _⟩ := clocks_of_standing d hst
  have hta1 : S.ta d.pd.pr d.pd.th ≤ S.t1 d.pd.pr d.pd.th := by
    have : 0 ≤ 1 / S.inp.Gam := by positivity
    linarith [hblendEq]
  have hta := ta_mem_of_standing d hst
  have hIn : ∀ t ∈ Icc (S.t1 d.pd.pr d.pd.th) c, (steerBoxes d.cS d.pd d.j).InAssumed (x t) := by
    intro t ht; have h := hass t ht; rwa [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
  have hx' : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta S.P
      (StageField.control d.pd.pr S.P S.clock (S.frozenAt d.pd.pr d.pd.th l))) (S.U d.pd.th)
      (S.t1 d.pd.pr d.pd.th) c x := hx
  have hentry : (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) ∈ blendC d.cB d.pd d.j := by
    have h := hB (S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩
    rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
    exact ((Boxes.ofList_inRecovered _ _ _).1 h).1
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  have hG' := hst.hcGeq
  have hcbG := RecoverGTop.chartBudget_ofLetters d hst (by rw [hG']; rfl) (by rw [hG']; rfl)
    (by rw [hG']; rfl) hst.hCdef
  have hpreC :=
    charts_along_preSteer d hst hcbG
        (ChartBudgetsOfStanding.blendChartBudgetR_of_standing d hst) hP hta
    hta1
  have hC := charts_along_steer d hst hcbS hR
    (hpreC (S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩)
  intro t ht
  have hA := hIn t ht
  rw [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj]
  change x t ∈ steerC d.cS d.pd d.j
  unfold steerC confine
  refine ⟨?_, fun i ↦ ?_⟩
  · exact (abs_psi_le hA B.sStar_nonneg B.psiTol_nonneg B.psiTol_le).trans B.psi_cap
  · have hdet0 : Mat2.det ((x (S.t1 d.pd.pr d.pd.th)).M i) = 1 := by
      rw [h0x]; exact (hentry.2 i).1
    have hdet := det_eq_one_along hx' i hdet0 t ht
    refine ⟨hdet, R.frame t ht i, ?_⟩
    have hσp := TrackLettersOfStanding.sigAt_prev_pos d hst
    have htar := B.target_pos
    rcases Nat.lt_trichotomy (i.val + 1) d.j with hlt | heq | hgt
    · obtain ⟨hlo, hhi, hz2⟩ := R.oldLen t ht i hlt
      have hi' : i.val ≠ d.j := by omega
      have hAr := AratioOld_window hA ⟨i.val, by omega⟩
      have hfin : (⟨(⟨i.val, (by omega : i.val < d.j - 1)⟩ : Fin (d.j - 1)).val, by omega⟩ :
          Fin (d.j + 1)) = i := Fin.ext rfl
      rw [hfin] at hAr
      have hσi := B.sig_pos i.val (by omega)
      have hζne : Readings.zeta S.P (x t) i ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hlo; linarith [B.conf_lenLo_pos]
      have hPpos := Pamp_pos_of_Aratio S.P (x t) i hσi (by linarith [B.aOldTolA_lt])
        (B.Nlay_pos i) hζne hAr.1
      have hΘ := abs_Theta_le_of_Aratio S.P (x t) i rfl (B.Nlay_pos i) hlo B.conf_lenLo_pos
        hPpos.le hAr.2 hσi
      have hΩ := OldStrainSteer.abs_OmegaOld_le hA ⟨i.val, by omega⟩
      refine ⟨?_, ?_, hlo, hhi, B.eighth_le_z2Lo.trans hz2, fun h ↦ absurd hlt (not_lt.2 h)⟩
      · unfold thetaCap; rw [ite_eq_right hi']; exact hΘ.trans (B.thetaOld_cap i hlt)
      · unfold omegaCap; rw [ite_eq_right hi']
        have hσabs : |sigAt d.pd i.val| = sigAt d.pd i.val := abs_of_pos hσi
        calc |(x t).Omega i| = |(x t).Omega ⟨i.val, by omega⟩| := rfl
          _ ≤ OldStrainSteer.omOldMax d.cS.carried * |sigAt d.pd i.val| := hΩ
          _ ≤ d.cS.conf.omegaK * sigAt d.pd i.val := by
              rw [hσabs]; exact mul_le_mul_of_nonneg_right B.omOld_cap hσi.le
    · have hi : i = prevIdx d.j := Fin.ext (by simp [prevIdx]; omega)
      subst hi
      have hi' : (prevIdx d.j).val ≠ d.j := by simp [prevIdx]; omega
      have hζne : Readings.zeta S.P (x t) (prevIdx d.j) ≠ 0 :=
        norm_pos_iff.1 (hth.len.trans_lt (hx.mem t ht (prevIdx d.j)).2.1)
      have hζ0 := zeta_prev_x0_pos d hst
      obtain ⟨h0lo, h0hi⟩ := zeta_prev_x0_window d hst
      obtain ⟨hwlo, hwhi⟩ := zetaPrev_norm_window hA hζne (norm_pos_iff.1 hζ0)
      have heA : 0 ≤ Real.exp (-d.cS.carried.rhoDriftPrevA) := (Real.exp_pos _).le
      have hlo : d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA) ≤
          ‖Readings.zeta S.P (x t) (prevIdx d.j)‖ :=
        (mul_le_mul_of_nonneg_right h0lo heA).trans hwlo
      have hhi : ‖Readings.zeta S.P (x t) (prevIdx d.j)‖ ≤
          d.C.lenHi * Real.exp d.cS.carried.rhoDriftPrevA :=
        hwhi.trans (mul_le_mul_of_nonneg_right h0hi (Real.exp_pos _).le)
      have hζlo0 : 0 < d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA) :=
        mul_pos B.C_lenLo_pos (Real.exp_pos _)
      obtain ⟨hAr1, hAr2⟩ := Aratio_box hA
      have hPpos := Pamp_pos_of_Aratio S.P (x t) (prevIdx d.j) hσp (by linarith [B.aPrevTolA_lt])
        (B.Nlay_pos _) hζne hAr1
      have hΘ := abs_Theta_le_of_Aratio S.P (x t) (prevIdx d.j) rfl (B.Nlay_pos _) hlo hζlo0
        hPpos.le hAr2 hσp
      refine ⟨?_, ?_, B.lenPrev_lo.trans hlo, hhi.trans B.lenPrev_hi, ?_⟩
      · unfold thetaCap; rw [ite_eq_right hi']; exact hΘ.trans B.thetaPrev_cap
      · unfold omegaCap; rw [ite_eq_right hi']
        have h := abs_Omega_prev_le hA hσp.le
        have : ((prevIdx d.j).val : ℕ) = d.j - 1 := rfl
        rw [this]
        exact h.trans (mul_le_mul_of_nonneg_right B.omPrev_cap hσp.le)
      · have hφ : |BoxesGrowth.tiltChart S.P (x t) (prevIdx d.j)| ≤
            d.cS.phiPrevA * varpiAt d.pd d.j := by
          have hb := bound_of_inAssumed_steer hA (spec_phiPrevS_mem d.cS d.pd d.j)
          exact abs_le.2 hb
        have h := zeta2_ge_of_chart S.P (x t) (prevIdx d.j) (hC t ht _) hlo hζlo0.le hφ
          B.phiPrev_le_pi
        exact ⟨B.eighth_le_z2Lo.trans (B.z2Prev_cap.trans h), fun _ ↦ B.z2Prev_cap.trans h⟩
    · have hi : i = Fin.last d.j := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      subst hi
      have hi' : (Fin.last d.j).val = d.j := Fin.val_last _
      obtain ⟨_, hPhi⟩ := PampTop_window hA htar
      have hΘneg := ThetaTop_neg hA htar B.pTopLoA_pos
      obtain ⟨hLlo, hLhi⟩ := zetaTop_norm_mem hA
      have hz2 : d.cS.conf.z2Lo ≤ Readings.zeta S.P (x t) (Fin.last d.j) 1 := by
        have hφ : |BoxesGrowth.tiltChart S.P (x t) (Fin.last d.j)| ≤
            d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j :=
          phiTop_box hA
        have hlenLoA : 0 ≤ d.cS.lenLoA := B.conf_lenLo_pos.le.trans B.lenTop_lo
        have h := zeta2_ge_of_chart S.P (x t) (Fin.last d.j) (hC t ht _) hLlo hlenLoA hφ
          B.phiTop_le_pi
        exact B.z2Top_cap.trans h
      refine ⟨?_, ?_, B.lenTop_lo.trans hLlo, hLhi.trans B.lenTop_hi, B.eighth_le_z2Lo.trans hz2,
        fun _ ↦ hz2⟩
      · unfold thetaCap; rw [ite_eq_left hi']
        have : |(x t).Theta (Fin.last d.j)| = Readings.Pamp (x t) (Fin.last d.j) := by
          unfold Readings.Pamp; rw [abs_of_neg hΘneg]
        rw [this]
        exact hPhi.trans (mul_le_mul_of_nonneg_right B.thetaTop_cap htar.le)
      · unfold omegaCap; rw [ite_eq_left hi']
        exact (abs_Omega_le_of_slope (x t) (Fin.last d.j) hΘneg (R.slope t ht) hPhi).trans
          B.omTop_cap

end AffineCore.Skeleton.StageAux.RecoverSCompactGlue
