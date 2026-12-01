/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AmplitudeDrift.OlderLayers

public import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper.GrowthList
public import AffineCore.Skeleton.Leaves.R05Rec

/-!
# Upper recovery of the older growth boxes

`GrowthOlderLayersUpperStatement.proof` is the stage-schema leaf for the upper edges of all growth
boxes from index 9 on. The box and hypothesis constants are the letters (`v9t_box_letters`,
`v9t_C_letters`), the schedule bounds the drift rates (`v9t_sched_*`, `v9t_rhoRateAt_le`,
`v9t_logPRateFine_le`), and the budgets `v9t_aOld_budget_of` fit the drifts inside the hold
allowances, which gives `v9t_omA_upper_of` and `v9t_main`. The layout of the growth list, the
starting values and the planting bound on the relative tilts are in
`AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper.GrowthList`.
-/

public section

noncomputable section
open Set

namespace AffineCore.Leaves
namespace GrowthOlderLayersUpperStatement
open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.GrowthRates
  Skeleton.StageAux.RecoverGParentCore Skeleton.StageAux.RecoverGParent
  Protocol Protocol.StageSetup Protocol.StageSetup.Boxes

/-- Along a generic growth run the relative tilt of every layer below the top stays below
`vthOldHiR s_i`. -/
private theorem v9t_vthOld_upper_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i.val + 1 ≤ d.j) {t : ℝ}
    (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    relTilt (Readout.stageSetup d.pd d.j).P (x t) i ≤
      d.cG.box.vthOldHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s i := by
  have hip : i ≤ prevIdx d.j := by simp [Fin.le_def, prevIdx]; omega
  have hmono :=
    v9t_relTilt_upper_of d hst (RecoverGTop.chartBudgetG_of_standing d hst) hrun i hip ht
  refine hmono.trans ?_
  obtain ⟨h0, h1⟩ := v9t_relTilt_x0 d hst
  rcases Nat.eq_zero_or_pos i.val with hz | hpos
  · rw [h0 i hz]
    have h := hst.growthFacts.vthOld_one_hi
    have : (Frozen.ofStage d.cG.cap d.pd d.j).s i = Readout.tiltS d.pd 0 := by
      change Readout.tiltS d.pd i.val = _; rw [hz]
    rw [this]; exact h
  · rw [← h1 i (by omega)]
    have hv := (InitGrowth.vartheta_at_tIn hst.hH (i.val + 1) (by omega) (by omega)).2
    have hf := hst.growthFacts.vthOld_hi (i.val + 1) (by omega) (by omega)
    have hs : d.S.sTilt d.P d.N1 d.k (i.val + 1) = (Frozen.ofStage d.cG.cap d.pd d.j).s i := by
      unfold LeafData.S LeafData.pd
      exact InitGrowth.readout_sTilt_eq_tiltS d.W d.P d.N1 d.k i.val
    unfold LeafData.S at hv hs
    unfold LeafData.pd at hs
    rw [hs] at hv hf
    exact hv.trans hf

/-- A guarded sum over `k < l ≤ p` is the sum over `Ioc k p`. -/
private theorem v9t_guard_sum_eq_Ioc (j : ℕ) (f : ℕ → ℝ) (k p : Fin (j + 1)) :
    (∑ l : Fin (j + 1), if k < l ∧ l ≤ p then f l.val else 0) =
      ∑ q ∈ Finset.Ioc k.val p.val, f q := by
  have h1 : (∑ l : Fin (j + 1), if k < l ∧ l ≤ p then f l.val else 0) =
      ∑ l : Fin (j + 1), (fun n : ℕ ↦ if k.val < n ∧ n ≤ p.val then f n else 0) l.val :=
    Finset.sum_congr rfl fun l _ ↦ by simp only [Fin.lt_def, Fin.le_def]
  rw [h1, Fin.sum_univ_eq_sum_range (fun n ↦ if k.val < n ∧ n ≤ p.val then f n else 0) (j + 1),
    ← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩

/-- In standing the growth box constants are the letters: `phiPrevA = 2 (C_φ + C_ϑ)`,
`vthOldHiA = 2 C_ϑ`, the vorticity edges `c_W/2`, `2 C_W`, `c_W`, `C_W` and
`aOldR = kAmpHold εs`. -/
theorem v9t_box_letters (d : LeafData) (hst : GenStanding d) :
    d.cG.box.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth) ∧ d.cG.box.vthOldHiA = 2 * d.W.Cvth ∧
      d.cG.box.OmOldLoA = d.W.cW / 2 ∧ d.cG.box.OmOldHiA = 2 * d.W.CW ∧
      d.cG.box.OmOldLoR = d.W.cW ∧ d.cG.box.OmOldHiR = d.W.CW ∧
      d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by
  rw [hst.hcGeq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The tilt cap of an older layer, `phiPrevA ϖ` plus its angle sum, is at most `3 C_ϑ s_{i+1}` when
the later tilts and `ϖ` are small against `s_{i+1}`. -/
private theorem v9t_tiltcap_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j)
    (htail : (∑ q ∈ Finset.Ioc (i.val + 1) (prevIdx d.j).val, Readout.tiltS d.pd q) ≤
      d.epsS * Readout.tiltS d.pd (i.val + 1))
    (hvarpi : (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ d.epsS * Readout.tiltS d.pd (i.val + 1)) :
    d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi + oldTiltSum d.cG d.pd d.j i ≤
      3 * d.W.Cvth * Readout.tiltS d.pd (i.val + 1) := by
  obtain ⟨hφA, hvA, -⟩ := v9t_box_letters d hst
  have hs0 : 0 ≤ Readout.tiltS d.pd (i.val + 1) :=
    ((frozen_pos_of_standing hst d.cG.cap).s_pos ⟨i.val + 1, by omega⟩).le
  have hsum : oldTiltSum d.cG d.pd d.j i =
      ∑ q ∈ Finset.Ioc i.val (prevIdx d.j).val, d.cG.box.vthOldHiA * Readout.tiltS d.pd q := by
    unfold oldTiltSum
    exact v9t_guard_sum_eq_Ioc d.j (fun q ↦ d.cG.box.vthOldHiA * Readout.tiltS d.pd q)
        i (prevIdx d.j)
  have hpv : (prevIdx d.j).val = d.j - 1 := rfl
  have hsplit : ∑ q ∈ Finset.Ioc i.val (prevIdx d.j).val,
      d.cG.box.vthOldHiA * Readout.tiltS d.pd q =
      d.cG.box.vthOldHiA * Readout.tiltS d.pd (i.val + 1) +
        d.cG.box.vthOldHiA * ∑ q ∈ Finset.Ioc (i.val + 1) (prevIdx d.j).val,
          Readout.tiltS d.pd q := by
    have h : Finset.Ioc i.val (prevIdx d.j).val =
        insert (i.val + 1) (Finset.Ioc (i.val + 1) (prevIdx d.j).val) := by
      grind
    rw [h, Finset.sum_insert (by simp), Finset.mul_sum]
  rw [hsum, hsplit, hφA, hvA]
  have hneg := hst.hsmall.oldTilt_neg
  have hε4 : d.epsS ≤ 1 / 4 :=
    hst.hsmall.epss_le_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcv : d.W.cvth ≤ d.W.Cvth := by linarith [hst.hW.cvth_lt, hst.hW.Cvth_gt]
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      d.W.cvth / 4 * Readout.tiltS d.pd (i.val + 1) := by
    rcases le_or_gt 0 (d.W.Cphi + d.W.Cvth) with hp | hn
    · have := mul_le_mul_of_nonneg_left hvarpi (by linarith : (0 : ℝ) ≤ 2 * (d.W.Cphi + d.W.Cvth))
      have h3 := mul_le_mul_of_nonneg_right hneg hs0
      nlinarith
    · have hϖ : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).varpi :=
        (frozen_pos_of_standing hst d.cG.cap).varpi_pos.le
      have : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hϖ
      have : 0 ≤ d.W.cvth / 4 * Readout.tiltS d.pd (i.val + 1) :=
        mul_nonneg (by linarith [hst.hW.cvth_pos]) hs0
      linarith
  have h2 := mul_le_mul_of_nonneg_left htail (by linarith : (0 : ℝ) ≤ 2 * d.W.Cvth)
  have h3 : 2 * d.W.Cvth * (d.epsS * Readout.tiltS d.pd (i.val + 1)) ≤
      d.W.Cvth / 2 * Readout.tiltS d.pd (i.val + 1) := by
    nlinarith [mul_nonneg hCv hs0]
  have h4 := mul_le_mul_of_nonneg_right hcv hs0
  nlinarith [mul_nonneg hCv hs0]

/-- In standing the schedule fact (S14) holds at stage `j + 1`. -/
private theorem v9t_sched_S14 (d : LeafData) (hst : GenStanding d) :
    sched_S14 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
      (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k) (d.j + 1) :=
  (hst.hschedF (d.j + 1) (BootBReadback.ctx_clockLaw d hst)).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- From the schedule, `σ_{q-1} s_q ≤ εs σ_q s_{q+1}` for `2 ≤ q ≤ j`. -/
theorem v9t_sched_sigma_s_step (d : LeafData) (hst : GenStanding d) (q : ℕ) (h2 : 2 ≤ q)
    (hq : q ≤ d.j) :
    d.S.sigma (q - 1) * d.S.sTilt d.P d.N1 d.k q ≤
      d.epsS * (d.S.sigma q * d.S.sTilt d.P d.N1 d.k (q + 1)) :=
  sched_S14.sigma_s_step (v9t_sched_S14 d hst) h2 (by omega)

/-- From the schedule, `A₀ ≤ εs σ_{q-1}^2 s_q` for `2 ≤ q ≤ j + 1`. -/
private theorem v9t_sched_A0_le (d : LeafData) (hst : GenStanding d) (q : ℕ) (h2 : 2 ≤ q)
    (hq : q ≤ d.j + 1) :
    d.P.A0 ≤ d.epsS * (d.S.sigma (q - 1) ^ 2 * d.S.sTilt d.P d.N1 d.k q) :=
  sched_S14.A0_le_sigma_sq_s (v9t_sched_S14 d hst) h2 hq

/-- From the schedule, `(1 - εs) ∑_{1 ≤ i ≤ q-2} σ_i s_{i+1} ≤ s_{q-1} σ_{q-2}` for
`3 ≤ q ≤ j + 1`. -/
theorem v9t_sched_sum_sigma_s (d : LeafData) (hst : GenStanding d) (q : ℕ) (h3 : 3 ≤ q)
    (hq : q ≤ d.j + 1) :
    (1 - d.epsS) * (∑ i ∈ Finset.Icc 1 (q - 2), d.S.sigma i * d.S.sTilt d.P d.N1 d.k (i + 1)) ≤
      d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2) :=
  sched_S14.sum_sigma_s (v9t_sched_S14 d hst) h3 hq

/-- For `2 ≤ a ≤ j + 1`, the time from `tIn a` to the end `tIn (j + 1) + horizon` of the current
stage is at most `C_T / σ_{a-2}`. -/
theorem v9t_sched_elapsed (d : LeafData) (hst : GenStanding d) (a : ℕ) (ha : 2 ≤ a)
    (hab : a ≤ d.j + 1) :
    (d.S.tIn (d.j + 1) - d.S.tIn a) + (Readout.stageSetup d.pd d.j).inp.horizon ≤
      d.W.CT / d.S.sigma (a - 2) := by
  have hj := hst.one_le
  have hhor : (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / d.S.sigma (d.j - 1) := by
    change (Readout.inputs d.pd d.j).horizon = _
    unfold LeafData.pd LeafData.S
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change (if d.j + 1 ≤ 1 then
        _ else d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
    rw [ite_eq_right (by omega)]
  obtain ⟨t, ht⟩ : ∃ t, d.j + 1 = a + t := ⟨d.j + 1 - a, by omega⟩
  have htel := Leaves.SteerOlderLayersUpperStatement.v9t_sched_tIn_sub_le d hst a ha t (by omega)
  rw [← ht] at htel
  have hsum := Leaves.SteerOlderLayersUpperStatement.v9t_sched_inv_sigma_sum d hst (a - 2) (d.j - 1)
      (by omega) (by omega)
  have e : a - 2 + t = d.j - 1 := by omega
  rw [e] at htel
  have hCS : 0 ≤ d.W.CS := by linarith [hst.hW.CS_gt]
  have hε : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hσ : 0 < d.S.sigma (a - 2) := hst.sigma_pos (by omega)
  have hsplit : ∑ i ∈ Finset.Ico (a - 2) (d.j - 1), 1 / d.S.sigma i + 1 / d.S.sigma (d.j - 1) =
      ∑ i ∈ Finset.Ico (a - 2) (d.j - 1 + 1), 1 / d.S.sigma i := by
    rw [Finset.sum_Ico_succ_top (by omega)]
  calc (d.S.tIn (d.j + 1) - d.S.tIn a) + (Readout.stageSetup d.pd d.j).inp.horizon
      ≤ d.W.CS * ∑ i ∈ Finset.Ico (a - 2) (d.j - 1),
        1 / d.S.sigma i + d.W.CS / d.S.sigma (d.j - 1) := by
        linarith
    _ = d.W.CS * ∑ i ∈ Finset.Ico (a - 2) (d.j - 1 + 1), 1 / d.S.sigma i := by rw [← hsplit]; ring
    _ ≤ d.W.CS * (1 / ((1 - d.epsS) * d.S.sigma (a - 2))) := mul_le_mul_of_nonneg_left hsum hCS
    _ ≤ d.W.CT / d.S.sigma (a - 2) := by
        change _ ≤ 2 * d.W.CS / d.S.sigma (a - 2)
        rw [mul_one_div, div_le_div_iff₀ (mul_pos (by linarith) hσ) hσ]
        have h1 : 1 ≤ 2 * (1 - d.epsS) := by linarith
        have h2 : d.W.CS * d.S.sigma (a - 2) * 1 ≤
            d.W.CS * d.S.sigma (a - 2) * (2 * (1 - d.epsS)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hCS hσ.le)
        linarith [h2]

section RateDomination

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.GrowthRates
  Skeleton.StageAux.CarriedDrift

/-- In standing the absolute bound of the older vorticities is `2 C_W`. -/
theorem v9t_omOldAbs_eq (d : LeafData) (hst : GenStanding d) : omOldAbs d.cG = 2 * d.W.CW := by
  have h1 : d.cG.box.OmOldLoA = d.W.cW / 2 := by rw [hst.hcGeq]; rfl
  have h2 : d.cG.box.OmOldHiA = 2 * d.W.CW := by rw [hst.hcGeq]; rfl
  have hcW := hst.hW.cW_pos
  have hcW' := hst.hW.cW_lt
  have hCW : 1 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  unfold omOldAbs
  rw [h1, h2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact max_eq_right (by linarith)

/-- In standing the assumed upper edge of the older relative tilts is `vthOldHiA = 2 C_ϑ`. -/
theorem v9t_vthOldHiA_eq (d : LeafData) (hst : GenStanding d) : d.cG.box.vthOldHiA =
    2 * d.W.Cvth := by
  rw [hst.hcGeq]; rfl

/-- The angle sum between layers `k < i` is at most `2 C_ϑ (1 + εs) s_{k+2}`. -/
theorem v9t_tiltSumBetween_le (d : LeafData) (hst : GenStanding d) (k i : Fin (d.j + 1))
    (hki : k < i) (hi : i.val + 1 ≤ d.j) :
    tiltSumBetween d.cG d.pd d.j k i ≤
      2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
  unfold tiltSumBetween
  have hs : ∀ l : Fin (d.j + 1), Readout.tiltS d.pd l.val = d.S.sTilt d.P d.N1 d.k (l.val + 1) :=
    fun l ↦ (InitGrowth.readout_sTilt_eq_tiltS d.W d.P d.N1 d.k l.val).symm
  have h1 : (∑ l : Fin (d.j + 1),
      if k < l ∧ l ≤ i then d.cG.box.vthOldHiA * Readout.tiltS d.pd l.val else 0) =
      d.cG.box.vthOldHiA * ∑ r ∈ Finset.Ico (k.val + 1) (i.val + 1),
        d.S.sTilt d.P d.N1 d.k (r + 1) := by
    rw [Finset.mul_sum,
        ← AffineCore.StageAnalysis.OldStrainDriftAlongStatement.c3s_sum_guard_Ico k i
        (fun r ↦
        d.cG.box.vthOldHiA * d.S.sTilt d.P d.N1 d.k (r + 1))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp [hs l]
  rw [h1, v9t_vthOldHiA_eq d hst,
      Finset.sum_Ico_add' (fun r ↦ d.S.sTilt d.P d.N1 d.k r) (k.val + 1) (i.val + 1) 1,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hCv : 0 ≤ 2 * d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  apply mul_le_mul_of_nonneg_left _ hCv
  have hIco : Finset.Ico (k.val + 1 + 1 + 1) (i.val + 1 + 1) =
      Finset.Ioc (k.val + 2) (i.val + 1) := by
    grind
  rw [hIco, show k.val + 1 + 1 = k.val + 2 by omega]
  have htail := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt_tail d hst (k.val + 2)
      (i.val + 1) (by omega) (by omega) (by omega)
  linarith

/-- The rate `rhoRateAt` of a layer `i` below the top is at most `7 C_W C_ϑ σ_i s_{i+1}`. -/
private theorem v9t_rhoRateAt_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i ≤
      7 * d.W.CW * d.W.Cvth * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1)) := by
  have hi1 : i.val + 1 ≤ d.j := by
    have hj := hst.one_le
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hCW : 1 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hK : 0 ≤ d.W.CW * d.W.Cvth := by positivity
  have hσi : 0 < d.S.sigma i.val := hst.sigma_pos (by omega)
  by_cases h0 : i.val = 0
  · have : rhoRateAt d.cG d.pd d.j i = 0 := by
      unfold rhoRateAt
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right (fun hk ↦ absurd (Fin.lt_def.1 hk) (by omega))]
    rw [this]
    obtain ⟨hs, -, -⟩ : 0 < d.S.sTilt d.P d.N1 d.k (i.val + 1) ∧ True ∧ True := by
      rcases Nat.lt_or_ge (i.val + 1) 2 with _ | hge
      · have : i.val + 1 = 1 := by omega
        rw [this]
        refine ⟨?_, trivial, trivial⟩
        have := hst.schedBelow 0 (by omega)
        simpa using this.sTilt_pos
      · exact ⟨(Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst
            (i.val + 1) hge (by omega)).1, trivial, trivial⟩
    positivity
  have h1 : 1 ≤ i.val := by omega
  have hσ : ∀ k : Fin (d.j + 1), Readout.sigma d.pd k.val = d.S.sigma (k.val + 1) :=
    fun k ↦ (Bridge.readout_sigma_succ d.W d.P d.N1 d.k k.val).symm
  have hterm : ∀ k : Fin (d.j + 1), k < i →
      1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) * tiltSumBetween d.cG d.pd d.j k i ≤
        (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
          (d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1)) := by
    intro k hk
    rw [one_mul, v9t_omOldAbs_eq d hst, hσ k]
    have hσk : 0 < d.S.sigma (k.val + 1) := hst.sigma_pos (by have := Fin.lt_def.1 hk; omega)
    have ht := v9t_tiltSumBetween_le d hst k i hk hi1
    have h0' : 0 ≤ 2 * d.W.CW * d.S.sigma (k.val + 1) := by positivity
    calc 2 * d.W.CW * d.S.sigma (k.val + 1) * tiltSumBetween d.cG d.pd d.j k i
        ≤ 2 * d.W.CW * d.S.sigma (k.val + 1) *
          (2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2))) :=
          mul_le_mul_of_nonneg_left ht h0'
      _ = (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
          (d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1)) := by
          linarith
  have hsum : rhoRateAt d.cG d.pd d.j i ≤ (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
      ∑ k : Fin (d.j + 1),
        (if k < i then d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1) else 0) := by
    unfold rhoRateAt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · exact hterm k hk
    · simp
  have hguard := c3_sum_guard_eq_range i (fun p ↦
      d.S.sigma (p + 1) * d.S.sTilt d.P d.N1 d.k (p + 1 + 1))
  rw [hguard] at hsum
  have hshift : ∑ p ∈ Finset.range i.val, d.S.sigma (p + 1) * d.S.sTilt d.P d.N1 d.k (p + 1 + 1) =
      ∑ p ∈ Finset.Ico 1 (i.val + 1), d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_add' (fun p ↦
        d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1)) 0 i.val 1]
  rw [hshift, Finset.sum_Ico_succ_top h1] at hsum
  obtain ⟨hspos, -, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 1)
      (by omega) (by omega)
  have hmain : 0 ≤ d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) := by positivity
  have hold0 : 0 ≤ ∑ p ∈ Finset.Ico 1 i.val, d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [Finset.mem_Ico] at hp
    have := hst.sigma_pos (i := p) (by omega)
    obtain ⟨hs', -, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (p + 1)
        (by omega) (by omega)
    positivity
  have hold : (1 - d.epsS) * ∑ p ∈ Finset.Ico 1 i.val,
      d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) ≤
      d.epsS * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1)) := by
    rcases Nat.lt_or_ge (i.val + 1) 3 with hlt | h3
    · have he : Finset.Ico 1 i.val = ∅ := by
        ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [he, Finset.sum_empty, mul_zero]
      exact mul_nonneg hεs hmain
    · have hIcc : Finset.Ico 1 i.val = Finset.Icc 1 (i.val + 1 - 2) := by rfl
      rw [hIcc]
      have hs := v9t_sched_sum_sigma_s d hst (i.val + 1) h3 (by omega)
      rw [show i.val + 1 - 1 = i.val by omega, show i.val + 1 - 2 = i.val - 1 by omega] at hs
      have hstep := v9t_sched_sigma_s_step d hst i.val (by omega) (by omega)
      calc _ ≤ d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) := hs
        _ = d.S.sigma (i.val - 1) * d.S.sTilt d.P d.N1 d.k i.val := mul_comm _ _
        _ ≤ d.epsS * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1)) := hstep
  set Sold := ∑ p ∈ Finset.Ico 1 i.val, d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1)
  set M := d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1)
  have hcore : 4 * (1 + d.epsS) * (Sold + M) ≤ 7 * M := by nlinarith
  calc rhoRateAt d.cG d.pd d.j i ≤ (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) * (Sold + M) := hsum
    _ = (d.W.CW * d.W.Cvth) * (4 * (1 + d.epsS) * (Sold + M)) := by ring
    _ ≤ (d.W.CW * d.W.Cvth) * (7 * M) := mul_le_mul_of_nonneg_left hcore hK
    _ = 7 * d.W.CW * d.W.Cvth * M := by ring

end RateDomination

/-- The frozen tilt amplitude of the stage is the readout's `ϖ_{j+1}`. -/
private theorem v9t_varpi_eq (d : LeafData) (hst : GenStanding d) :
    (Frozen.ofStage d.cG.cap d.pd d.j).varpi = d.S.varpi d.P d.N1 d.k (d.j + 1) := by
  have hj := hst.one_le
  change (Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle = _
  unfold LeafData.pd LeafData.S
  rw [← Skeleton.ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j,
    ← Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j]
  unfold SkeletonReadout.varpi SkeletonReadout.Lam SkeletonReadout.sTilt tiltAmplitude steerRate
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The tilts of the layers after `i + 1` up to the previous one sum to at most `εs s_{i+1}`. -/
private theorem v9t_tiltS_tail (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    (∑ q ∈ Finset.Ioc (i.val + 1) (prevIdx d.j).val, Readout.tiltS d.pd q) ≤
      d.epsS * Readout.tiltS d.pd (i.val + 1) := by
  have hpv : (prevIdx d.j).val = d.j - 1 := rfl
  have hre : (∑ q ∈ Finset.Ioc (i.val + 1) (prevIdx d.j).val, Readout.tiltS d.pd q) =
      ∑ l ∈ Finset.Ioc (i.val + 2) d.j, d.S.sTilt d.P d.N1 d.k l := by
    rw [hpv]
    have h : Finset.Ioc (i.val + 2) d.j =
        (Finset.Ioc (i.val + 1) (d.j - 1)).map (addRightEmbedding 1) := by
      rw [Finset.map_add_right_Ioc]; congr 1; omega
    rw [h, Finset.sum_map]
    exact Finset.sum_congr rfl fun q _ ↦ GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d q
  rw [hre, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d (i.val + 1)]
  exact Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt_tail d hst (i.val + 2) d.j (by omega)
      (by omega) (by omega)

/-- The tilt amplitude `ϖ` of the stage is at most `εs s_{i+1}` for every layer `i ≤ j - 2`. -/
private theorem v9t_varpi_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ d.epsS * Readout.tiltS d.pd (i.val + 1) := by
  rw [v9t_varpi_eq d hst, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d (i.val + 1)]
  change d.S.varpi d.P d.N1 d.k (d.j + 1) ≤ d.epsS * d.S.sTilt d.P d.N1 d.k (i.val + 2)
  have hε0 := hst.hεs.le
  have hε1 : d.epsS ≤ 1 := by linarith [hst.hsmall.epss_le_half]
  have h1 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_varpi_le d hst (d.j + 1)
      (by omega) le_rfl
  have hs2 : 0 ≤ d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
    (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 2)
        (by omega) (by omega)).1.le
  rw [Nat.add_sub_cancel] at h1
  rcases Nat.lt_or_ge (i.val + 2) d.j with hlt | hge
  · have h2 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt_tail d hst (i.val + 2) d.j
        (by omega) hlt.le (by omega)
    have h3 : d.S.sTilt d.P d.N1 d.k d.j ≤ ∑ l ∈ Finset.Ioc (i.val + 2) d.j,
        d.S.sTilt d.P d.N1 d.k l :=
      Finset.single_le_sum (f := fun l ↦ d.S.sTilt d.P d.N1 d.k l)
        (fun l hl ↦
          (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst l (by simp at hl; omega)
            (by simp at hl; omega)).1.le)
        (Finset.mem_Ioc.2 ⟨hlt, le_rfl⟩)
    have h4 : d.S.sTilt d.P d.N1 d.k d.j ≤ d.epsS * d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
      h3.trans h2
    calc d.S.varpi d.P d.N1 d.k (d.j + 1) ≤ d.epsS * d.S.sTilt d.P d.N1 d.k d.j := h1
      _ ≤ d.epsS * (d.epsS * d.S.sTilt d.P d.N1 d.k (i.val + 2)) := mul_le_mul_of_nonneg_left h4 hε0
      _ ≤ 1 * (d.epsS * d.S.sTilt d.P d.N1 d.k (i.val + 2)) :=
        mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε0 hs2)
      _ = _ := one_mul _
  · have e : d.S.sTilt d.P d.N1 d.k d.j = d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
      congrArg (d.S.sTilt d.P d.N1 d.k) (by omega)
    rw [e] at h1
    exact h1

/-- The rate `c3_omOldRate` of an older vorticity is at most `kOmRate σ_i^2 s_{i+1}`. -/
theorem v9t_omOldRate_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    CarriedDrift.c3_omOldRate d.cG d.pd d.j i ≤
      d.L.kOmRate * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
      Readout.tiltS d.pd (i.val + 1) := by
  have hcap := v9t_tiltcap_le d hst i hi (v9t_tiltS_tail d hst i hi) (v9t_varpi_le d hst i hi)
  have ha0 := v9t_aOldA_nonneg d hst
  have ha1 : d.cG.box.aOldA ≤ 1 / 2 := by
    rw [v9t_aOldA_eq d hst]
    have h1 := hst.hsmall.ampHold_eps
    have h2 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hdom := hst.hDom.kOmRate_dom
  have hs0 : 0 ≤ Readout.tiltS d.pd (i.val + 1) :=
    ((frozen_pos_of_standing hst d.cG.cap).s_pos ⟨i.val + 1, by omega⟩).le
  have hσ2 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 := sq_nonneg _
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  unfold CarriedDrift.c3_omOldRate
  calc (1 + d.cG.box.aOldA) * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
        (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi + oldTiltSum d.cG d.pd d.j i)
      ≤ (1 + d.cG.box.aOldA) * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
          (3 * d.W.Cvth * Readout.tiltS d.pd (i.val + 1)) :=
        mul_le_mul_of_nonneg_left hcap (mul_nonneg (by linarith) hσ2)
    _ ≤ (3 / 2) * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
        (3 * d.W.Cvth * Readout.tiltS d.pd (i.val + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hσ2)
          (mul_nonneg (mul_nonneg (by norm_num) hCv) hs0)
    _ = (9 / 2 * d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
        Readout.tiltS d.pd (i.val + 1) := by ring
    _ ≤ d.L.kOmRate * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 *
        Readout.tiltS d.pd (i.val + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hσ2) hs0

/-- In standing the hypothesis constants are the letters: `ΩLandHi = 1 + v̄ + kOmegaLand εs`,
`omegaRate q = kOmRate σ_q² s_{q+1}`, `ΩLandLo = 1/3 - kOmegaLand εs`, `aTolLand = kClock εs`, and
`aRate q = kARate s_q σ_{q-1}` for `q ≥ 2`. -/
theorem v9t_C_letters (d : LeafData) (hst : GenStanding d) :
    d.C.OmegaLandHi = 1 + d.W.vbar + d.L.kOmegaLand * d.epsS ∧
      (∀ q : ℕ, d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q =
        d.L.kOmRate * d.S.sigma q ^ 2 * d.S.sTilt d.P d.N1 d.k (q + 1)) ∧
      d.C.OmegaLandLo = 1 / 3 - d.L.kOmegaLand * d.epsS ∧ d.C.aTolLand = d.L.kClock * d.epsS ∧
      (∀ q : ℕ, 2 ≤ q → d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q =
        d.L.kARate * d.S.sTilt d.P d.N1 d.k q * d.S.sigma (q - 1)) := by
  rw [hst.hCdef]
  exact ⟨rfl, fun q ↦ rfl, rfl, rfl, fun q hq ↦ by
    change (if q = 1 then _ else _) = _
    rw [ite_eq_right (by omega)]⟩

/-- The rate `aRate` at the first stage is `kARate s_1 σ₀^2 / σ_1`. -/
theorem v9t_aRate_one (d : LeafData) (hst : GenStanding d) :
    d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) 1 = d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 *
      d.S.sigma 0 ^ 2 / d.S.sigma 1 := by
  rw [hst.hCdef]
  change (if (1 : ℕ) = 1 then d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1
    else d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma (1 - 1)) = _
  rw [ite_eq_left rfl]

/-- In standing the growth horizon is nonnegative. -/
theorem v9t_horizon_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
  have h1 := hst.growthFacts.taMax_fit
  have h2 := hst.growthFacts.taMax_nonneg
  unfold Protocol.StageSetup.thor at h1
  unfold LeafData.pd
  linarith

/-- For an older layer `i ≤ j - 2`, the landed ceiling `ΩLandHi σ_i` plus the landing drift
`omegaRate · (tIn - tB (i + 2))` and the growth drift `c3_omOldRate · horizon` is at most the
recovered edge `OmOldHiR σ_i`. -/
private theorem v9t_omOld_hi_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    d.C.OmegaLandHi * (Frozen.ofStage d.cG.cap d.pd d.j).sig i +
          d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
            (d.S.tIn (d.j + 1) - d.S.tB (i.val + 2)) +
        CarriedDrift.c3_omOldRate d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      d.cG.box.OmOldHiR * (Frozen.ofStage d.cG.cap d.pd d.j).sig i := by
  obtain ⟨hHi, hRate, -⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, -, hHiR, -⟩ := v9t_box_letters d hst
  have hσe : (Frozen.ofStage d.cG.cap d.pd d.j).sig i = d.S.sigma (i.val + 1) :=
    (v9t_sigma_eq d i).symm
  have hse : Readout.tiltS d.pd (i.val + 1) = d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
    GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d (i.val + 1)
  have hrate := v9t_omOldRate_le d hst i hi
  rw [hσe, hse] at hrate
  rw [hHi, hRate, hHiR, hσe]
  have htB : d.S.tB (i.val + 2) = d.S.tIn (i.val + 3) :=
    (hst.hH.times (i.val + 2) (by omega) (by omega)).2.2.2
  rw [htB]
  have hel := v9t_sched_elapsed d hst (i.val + 3) (by omega) (by omega)
  have hσ : 0 < d.S.sigma (i.val + 1) := hst.sigma_pos (i := i.val + 1) (by omega)
  obtain ⟨hs0, hsε, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 2)
      (by omega) (by omega)
  have hh := v9t_horizon_nonneg d hst
  have hwin := hst.hsmall.omega_window.2
  have hdom := hst.hDom.kOmegaIncr_dom2
  have hkR : 0 ≤ d.L.kOmRate := by linarith [hst.hDom.kOmRate_dom, hst.hW.Cvth_gt]
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hε0 := hst.hεs.le
  have hspan : d.S.sigma (i.val + 1) *
      ((d.S.tIn (d.j + 1) - d.S.tIn (i.val + 3)) + (Readout.stageSetup d.pd d.j).inp.horizon) ≤
        d.W.CT := by
    have e : i.val + 3 - 2 = i.val + 1 := by omega
    rw [e] at hel
    rw [le_div_iff₀ hσ] at hel
    linarith
  set σ := d.S.sigma (i.val + 1)
  set s := d.S.sTilt d.P d.N1 d.k (i.val + 2)
  set Δ := d.S.tIn (d.j + 1) - d.S.tIn (i.val + 3)
  set h := (Readout.stageSetup d.pd d.j).inp.horizon
  have h1 : CarriedDrift.c3_omOldRate d.cG d.pd d.j i * h ≤ d.L.kOmRate * σ ^ 2 * s * h :=
    mul_le_mul_of_nonneg_right hrate hh
  have h2 : d.L.kOmRate * σ ^ 2 * s * Δ + d.L.kOmRate * σ ^ 2 * s * h =
      d.L.kOmRate * s * σ * (σ * (Δ + h)) := by ring
  have h3 : d.L.kOmRate * s * σ * (σ * (Δ + h)) ≤ d.L.kOmRate * s * σ * d.W.CT :=
    mul_le_mul_of_nonneg_left hspan (mul_nonneg (mul_nonneg hkR hs0.le) hσ.le)
  have h4 : d.L.kOmRate * s * σ * d.W.CT ≤ d.L.kOmRate * d.epsS * σ * d.W.CT := by
    have := mul_le_mul_of_nonneg_left hsε hkR
    nlinarith [mul_nonneg hσ.le hCT.le]
  have h5 : d.L.kOmRate * d.W.CT * d.epsS ≤ d.L.kOmegaIncr * d.epsS :=
    mul_le_mul_of_nonneg_right hdom hε0
  have hmain : (1 + d.W.vbar + d.L.kOmegaLand * d.epsS) * σ + d.L.kOmRate * σ ^ 2 * s * Δ +
      CarriedDrift.c3_omOldRate d.cG d.pd d.j i * h ≤
        (1 + d.W.vbar + (d.L.kOmegaLand + d.L.kOmegaIncr) * d.epsS) * σ := by
    nlinarith [h1, h2, h3, h4, h5, hσ.le]
  exact hmain.trans (mul_le_mul_of_nonneg_right hwin hσ.le)

/-- The angle sum between layers `k < i` is at most `2 C_ϑ (1 + εs) s_{k+2}`. -/
private theorem v9t_tsb_le (d : LeafData) (hst : GenStanding d) (k i : Fin (d.j + 1)) (hki : k < i)
    (hi : i.val + 1 ≤ d.j) :
    tiltSumBetween d.cG d.pd d.j k i ≤
      2 * d.W.Cvth * (1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2) :=
  (v9t_tiltSumBetween_le d hst k i hki hi).trans_eq (by ring)

/-- `∑_{1 ≤ m ≤ i} σ_m s_{m+1} ≤ (1 + 2εs) σ_i s_{i+1}` for `1 ≤ i ≤ j - 1`: the last term
dominates. -/
private theorem v9t_sigma_s_sum_le (d : LeafData) (hst : GenStanding d) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i + 1 ≤ d.j) :
    ∑ m ∈ Finset.Icc 1 i, d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1) ≤
      (1 + 2 * d.epsS) * (d.S.sigma i * d.S.sTilt d.P d.N1 d.k (i + 1)) := by
  have hε0 := hst.hεs.le
  have hεh := hst.hsmall.epss_le_half
  have hσi : 0 ≤ d.S.sigma i := (hst.sigma_pos (i := i) (by omega)).le
  have hsi : 0 ≤ d.S.sTilt d.P d.N1 d.k (i + 1) :=
    (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i + 1) (by omega) (by omega)).1.le
  have hlast : 0 ≤ d.S.sigma i * d.S.sTilt d.P d.N1 d.k (i + 1) := mul_nonneg hσi hsi
  have hsplit : ∑ m ∈ Finset.Icc 1 i, d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1) =
      (∑ m ∈ Finset.Icc 1 (i - 1), d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1)) +
        d.S.sigma i * d.S.sTilt d.P d.N1 d.k (i + 1) := by
    have h : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by grind
    rw [h, Finset.sum_insert (by simp; omega), add_comm]
  rw [hsplit]
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · have : Finset.Icc 1 (i - 1) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty, zero_add]
    nlinarith
  · have h1 := v9t_sched_sum_sigma_s d hst (i + 1) (by omega) (by omega)
    have e1 : i + 1 - 2 = i - 1 := by omega
    have e2 : i + 1 - 1 = i := by omega
    rw [e1, e2] at h1
    have h2 := v9t_sched_sigma_s_step d hst i hge (by omega)
    have h1' : ∑ m ∈ Finset.Icc 1 (i - 1), d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1) ≤
        2 * (d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) := by
      have hS0 : 0 ≤ ∑ m ∈ Finset.Icc 1 (i - 1), d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1) :=
        Finset.sum_nonneg fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm
          exact mul_nonneg (hst.sigma_pos (i := m) (by omega)).le
            (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (m + 1)
              (by omega) (by omega)).1.le
      nlinarith
    nlinarith

/-- The base amplitude of the planting is `σ₀^2`. -/
private theorem v9t_A0_eq (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).P.A0 = d.S.sigma 0 ^ 2 := by
  have h0 : d.S.sigma 0 = d.P.sigma0 := (BootBReadback.ctx_clockLaw d hst).1
  unfold LeafData.pd
  rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq, h0]
  unfold DesignParams.sigma0
  rw [Real.sq_sqrt (by linarith [hst.hP.one_le_A0])]

/-- The rate `v9tLogPRateFine` is at most `kLogPRate σ_i^2 s_{i+1} / σ_{i+1}`. -/
theorem v9t_logPRateFine_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    v9tLogPRateFine d.cG d.pd d.j i ≤
      d.L.kLogPRate * (d.S.sigma i.val ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 1) /
        d.S.sigma (i.val + 1)) := by
  obtain ⟨-, hvA, -⟩ := v9t_box_letters d hst
  have hom := v9t_omOldAbs_eq d hst
  have ha0 := v9t_aOldA_nonneg d hst
  have ha1 : d.cG.box.aOldA ≤ 1 / 2 := by
    rw [v9t_aOldA_eq d hst]
    have h1 := hst.hsmall.ampHold_eps
    have h2 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hε0 := hst.hεs.le
  have hε4 : d.epsS ≤ 1 / 4 :=
    hst.hsmall.epss_le_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hCW : 1 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hσi : 0 < d.S.sigma i.val := hst.sigma_pos (i := i.val) (by omega)
  have hσi1 : 0 < d.S.sigma (i.val + 1) := hst.sigma_pos (i := i.val + 1) (by omega)
  have hsi1 : 0 < d.S.sTilt d.P d.N1 d.k (i.val + 1) := by
    rw [← GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d i.val]
    exact (frozen_pos_of_standing hst d.cG.cap).s_pos ⟨i.val, by omega⟩
  set Z := d.S.sigma i.val ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 1) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (sq_nonneg _) hsi1.le
  have hnum : (Readout.stageSetup d.pd d.j).P.A0 *
        (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i) +
      (∑ l : Fin (d.j + 1), if l < i then
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd
            d.j l i else 0) ≤
      7 * d.W.Cvth * Z := by
    rcases Nat.eq_zero_or_pos i.val with hz | hpos
    · have hi0 : i = 0 := Fin.ext hz
      have htsb : tiltSumBetween d.cG d.pd d.j 0 i = 0 := by
        unfold tiltSumBetween
        exact Finset.sum_eq_zero fun l _ ↦ by grind
      have hsum0 : (∑ l : Fin (d.j + 1), if l < i then
          (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd d.j l
              i else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [ite_eq_right]; rw [hi0]; exact Fin.not_lt_zero l
      rw [htsb, hsum0, add_zero, add_zero, v9t_A0_eq d hst, hvA,
          GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d 0, hZ, hz]
      rw [hz] at hsi1
      have hX : 0 ≤ d.W.Cvth * (d.S.sigma 0 ^ 2 * d.S.sTilt d.P d.N1 d.k (0 + 1)) :=
        mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hsi1.le)
      nlinarith [hX]
    · have hA0 := v9t_sched_A0_le d hst (i.val + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hA0
      have hA0' : (Readout.stageSetup d.pd d.j).P.A0 ≤ d.epsS * Z := by
        unfold LeafData.pd
        rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]; exact hA0
      have hA0nn : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 := by
        rw [v9t_A0_eq d hst]; exact sq_nonneg _
      have hbase : d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i ≤
          4 * d.W.Cvth := by
        have ht := v9t_tsb_le d hst 0 i (Fin.lt_def.2 (by rw [Fin.val_zero]; exact hpos)) (by omega)
        have hs2 :=
          (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (0 + 2)
              (by omega) (by omega)).2.1
        have hs1 : Readout.tiltS d.pd 0 ≤ 1 := by
          rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d 0]
          change d.S.sTilt d.P d.N1 d.k 1 ≤ 1
          unfold SkeletonReadout.sTilt stageTilt
          rw [ite_eq_left (by omega)]; exact hst.hP.sStar_lt_one.le
        rw [hvA]
        simp only [Fin.val_zero] at ht
        have hA : tiltSumBetween d.cG d.pd d.j 0 i ≤
            2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (0 + 2)) := by
          linarith
        have hB : (1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (0 + 2) ≤ 1 := by nlinarith
        have hC : 2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (0 + 2)) ≤
            2 * d.W.Cvth * 1 :=
          mul_le_mul_of_nonneg_left hB (by linarith)
        have hD : 2 * d.W.Cvth * Readout.tiltS d.pd 0 ≤ 2 * d.W.Cvth * 1 :=
          mul_le_mul_of_nonneg_left hs1 (by linarith)
        linarith
      have hterm : ∀ l : Fin (d.j + 1), (if l < i then
          (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd
              d.j l i else 0) ≤
          (if l < i then (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            (d.S.sigma (l.val + 1) * d.S.sTilt d.P d.N1 d.k (l.val + 1 + 1)) else 0) := by
        intro l
        split_ifs with hl
        · have hlv : l.val + 1 ≤ i.val := Fin.lt_def.1 hl
          have ht := v9t_tsb_le d hst l i hl (by omega)
          rw [GrowthFactsBRatesOfLetters.sigma_eq d l.val]
          have hσl : 0 ≤ d.S.sigma (l.val + 1) := (hst.sigma_pos (i := l.val + 1) (by omega)).le
          have hmono := Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigma_mono d hst
            (p := l.val + 1) (q := i.val) hlv (by omega)
          have htsb0 : 0 ≤ tiltSumBetween d.cG d.pd d.j l i := by
            unfold tiltSumBetween
            exact Finset.sum_nonneg fun l' _ ↦ by
              split_ifs
              · exact mul_nonneg hst.hcG.b1_vthOldHi_nonneg
                    ((frozen_pos_of_standing hst d.cG.cap).s_pos l').le
              · exact le_rfl
          calc (1 + d.cG.box.aOldA) * d.S.sigma (l.val + 1) ^ 2 * tiltSumBetween d.cG d.pd d.j l i
              ≤ (3 / 2) * (d.S.sigma (l.val + 1) * d.S.sigma i.val) *
                  (2 * d.W.Cvth * (1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (l.val + 2)) := by
                apply mul_le_mul (mul_le_mul (by linarith) (by nlinarith)
                    (sq_nonneg _) (by norm_num)) ht htsb0
                exact mul_nonneg (by norm_num) (mul_nonneg hσl hσi.le)
            _ = (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
                  (d.S.sigma (l.val + 1) * d.S.sTilt d.P d.N1 d.k (l.val + 1 + 1)) := by ring
        · exact le_rfl
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
      have hre : (∑ l : Fin (d.j + 1),
          if l < i then (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            (d.S.sigma (l.val + 1) * d.S.sTilt d.P d.N1 d.k (l.val + 1 + 1)) else 0) =
          (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            ∑ m ∈ Finset.Icc 1 i.val, d.S.sigma m * d.S.sTilt d.P d.N1 d.k (m + 1) := by
        rw [AffineCore.StageAnalysis.OldStrainDriftAlongStatement.c3d_guard_sum_eq_range d.j (fun
            q ↦
            (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            (d.S.sigma (q + 1) * d.S.sTilt d.P d.N1 d.k (q + 1 + 1))) i, ← Finset.mul_sum]
        congr 1
        have h : Finset.Icc 1 i.val = (Finset.range i.val).map (addRightEmbedding 1) := by
          rw [Finset.range_eq_Ico, Finset.map_add_right_Ico]
          ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [h, Finset.sum_map]
        rfl
      rw [hre] at hsum
      have hgeo := v9t_sigma_s_sum_le d hst i.val hpos (by omega)
      have hc0 : 0 ≤ 3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val := by positivity
      have hmain : (∑ l : Fin (d.j + 1), if l < i then
          (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd
              d.j l i else 0) ≤
          (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            ((1 + 2 * d.epsS) * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1))) :=
        hsum.trans (mul_le_mul_of_nonneg_left hgeo hc0)
      have hmain' : (3 * d.W.Cvth * (1 + d.epsS) * d.S.sigma i.val) *
            ((1 + 2 * d.epsS) * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1))) ≤
              6 * d.W.Cvth * Z := by
        rw [hZ]
        have : (1 + d.epsS) * (1 + 2 * d.epsS) ≤ 2 := by nlinarith
        have hZ' : 0 ≤ d.W.Cvth * (d.S.sigma i.val ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 1)) := by
          positivity
        nlinarith
      have htsb00 : 0 ≤ tiltSumBetween d.cG d.pd d.j 0 i := by
        unfold tiltSumBetween
        refine Finset.sum_nonneg fun l' _ ↦ ?_
        split_ifs
        · exact mul_nonneg hst.hcG.b1_vthOldHi_nonneg
              ((frozen_pos_of_standing hst d.cG.cap).s_pos l').le
        · exact le_rfl
      have hbase0 : 0 ≤ d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
          tiltSumBetween d.cG d.pd d.j 0 i :=
        add_nonneg (mul_nonneg hst.hcG.b1_vthOldHi_nonneg
          ((frozen_pos_of_standing hst d.cG.cap).s_pos 0).le) htsb00
      have hb : (Readout.stageSetup d.pd d.j).P.A0 *
          (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i) ≤
            d.W.Cvth * Z := by
        have h1 : (Readout.stageSetup d.pd d.j).P.A0 *
            (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i) ≤
            (d.epsS * Z) * (4 * d.W.Cvth) := mul_le_mul hA0' hbase hbase0 (mul_nonneg hε0 hZ0)
        have h2 : (d.epsS * Z) * (4 * d.W.Cvth) ≤ (1 / 4 * Z) * (4 * d.W.Cvth) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε4 hZ0) (by linarith)
        linarith
      linarith
  unfold v9tLogPRateFine
  rw [hom, GrowthFactsBRatesOfLetters.sigma_eq d i.val]
  have hden : 0 < (1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2 := by nlinarith
  rw [div_le_iff₀ hden]
  have hkL : 2 * d.W.CW + 30 * d.W.CW * d.W.Cvth ≤ d.L.kLogPRate := by
    have h1 := hst.hDom.kLogPRate_dom
    have h2 := hst.hDom.kCalG_dom
    have h3 : 2 * d.W.CW ≤ max (2 * d.W.CW) (max (2 * d.W.CWall) (d.W.vbar + 3 / 2)) :=
      le_max_left _ _
    nlinarith
  have hnum0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 *
        (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i) +
      (∑ l : Fin (d.j + 1), if l < i then
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd d.j l
            i else 0) := by
    have hs := fun l' : Fin (d.j + 1) ↦ ((frozen_pos_of_standing hst d.cG.cap).s_pos l').le
    have hvth := hst.hcG.b1_vthOldHi_nonneg
    have htsb : ∀ k' : Fin (d.j + 1), 0 ≤ tiltSumBetween d.cG d.pd d.j k' i := fun k' ↦ by
      unfold tiltSumBetween
      exact Finset.sum_nonneg fun l' _ ↦ by
        split_ifs
        · exact mul_nonneg hvth (hs l')
        · exact le_rfl
    have hA0nn : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 := by
      rw [v9t_A0_eq d hst]; exact sq_nonneg _
    refine add_nonneg (mul_nonneg hA0nn (add_nonneg (mul_nonneg hvth (hs 0)) (htsb 0)))
        (Finset.sum_nonneg fun l _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (htsb l)
    · exact le_rfl
  set N := (Readout.stageSetup d.pd d.j).P.A0 *
        (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + tiltSumBetween d.cG d.pd d.j 0 i) +
      (∑ l : Fin (d.j + 1), if l < i then
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * tiltSumBetween d.cG d.pd
            d.j l i else 0)
  set Pq := d.S.sigma (i.val + 1) * Z with hPq
  have hPq0 : 0 ≤ Pq := mul_nonneg hσi1.le hZ0
  have hA : N * (2 * d.W.CW * d.S.sigma (i.val + 1)) ≤ 14 * d.W.CW * d.W.Cvth * Pq := by
    have := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 2 * d.W.CW * d.S.sigma (i.val + 1))
    rw [hPq]; nlinarith
  have hB : 15 * d.W.CW * d.W.Cvth ≤ (1 - d.cG.box.aOldA) * d.L.kLogPRate := by
    have h0 : 0 ≤ 2 * d.W.CW + 30 * d.W.CW * d.W.Cvth := by positivity
    nlinarith
  have hC := mul_le_mul_of_nonneg_right hB hPq0
  have e : d.L.kLogPRate * (Z / d.S.sigma (i.val + 1)) *
      ((1 - d.cG.box.aOldA) * d.S.sigma (i.val + 1) ^ 2) =
      (1 - d.cG.box.aOldA) * d.L.kLogPRate * Pq := by grind
  rw [e]
  have hD : 0 ≤ d.W.CW * d.W.Cvth * Pq := by positivity
  linarith

/-- Along a generic growth run `log(-Θ_i)` of an older layer drifts from its planted value by at
most `v9tLogPRateFine (t - t_in)`. -/
theorem v9t_logP_drift_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i.val + 2 ≤ d.j) {t : ℝ}
    (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |Real.log (Readings.Pamp (x t) i / Readings.Pamp (Readout.stageSetup d.pd d.j).x0 i)| ≤
      v9tLogPRateFine d.cG d.pd d.j i * (t - (Readout.stageSetup d.pd d.j).tin) := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hpos := frozen_pos_of_standing hst d.cG.cap
  have ha1 := v9t_aOldA_lt_one d hst
  have hA0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 := by
    unfold LeafData.pd
    rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]
    linarith [hst.hP.one_le_A0]
  have hold : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, ∀ l : Fin (d.j + 1), l.val + 2 ≤ d.j →
      (d.cG.box.OmOldLoA * (Frozen.ofStage d.cG.cap d.pd d.j).sig l ≤ (x s).Omega l ∧
        (x s).Omega l ≤ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig l) ∧
      (1 - d.cG.box.aOldA ≤ ampRatio (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j).sig (x s) l ∧
        ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x s) l ≤
          1 + d.cG.box.aOldA) := by
    intro s hs
    have h := hass s hs
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := h
    exact h
  have hP : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, ∀ l : Fin (d.j + 1), l.val + 2 ≤ d.j →
      0 < Readings.Pamp (x s) l := fun s hs l hl ↦
    CarriedDrift.c3_Pamp_pos _ _ (x s) l ha1 (hpos.sig_pos l (by omega)) (v9t_nlay_pos d hst l)
      ((hold s hs l hl).2.1)
  have h := AffineCore.StageAnalysis.OldStrainDriftAlongStatement.c3d_abs_log_Pamp_le hx i
      (fun s hs ↦ hP s hs i hi)
      (R := v9tLogPRateFine d.cG d.pd d.j i) ?_ t ht
  · rw [hx0] at h; exact h
  intro s hs
  have hsI := Ioo_subset_Icc_self hs
  have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig i := hpos.sig_pos i (by omega)
  have hσ2 : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2 := by positivity
  obtain ⟨hΩb, hlo, hhi⟩ := hold s hsI i hi
  have hip : i ≤ prevIdx d.j := by simp [Fin.le_def, prevIdx]; omega
  have hcb := RecoverGTop.chartBudgetG_of_standing d hst
  have hz2 : ∀ l : Fin (d.j + 1), l ≤ i →
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) l 1 :=
    fun l hl ↦ zeta2_pos_of d hst hcb hrun l (hl.trans hip) s hsI
  have hB0 : |(Readout.stageSetup d.pd d.j).P.A0 *
      Real.sin
        (Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) i 0) + (x s).psi)| ≤
      (Readout.stageSetup d.pd d.j).P.A0 * (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 +
        tiltSumBetween d.cG d.pd d.j 0 i) := by
    rw [abs_mul, abs_of_nonneg hA0]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans ?_) hA0
    have hrel : relTilt (Readout.stageSetup d.pd d.j).P (x s) 0 =
        tiltChart (Readout.stageSetup d.pd d.j).P (x s) 0 + (x s).psi :=
          InitGrowth.relTilt_of_eq_zero _ _ rfl
    have e : Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) i 0) + (x s).psi =
        relTilt (Readout.stageSetup d.pd d.j).P (x s) 0 +
          OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) 0 i := by
      rw [hrel]; unfold OldStrainState.thetaIdx tiltChart; ring
    rw [e]
    refine (abs_add_le _ _).trans
        (add_le_add ?_ (RecoverGParent.thetaIdx_window_of d hst hcb (hass s hsI) 0
          i (Fin.zero_le _) hip).2)
    have h := hass s hsI
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hvth⟩ := h
    obtain ⟨hlo, hhi⟩ := hvth 0 (by simp; omega)
    have hs00 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).s 0 := (hpos.s_pos 0).le
    have hs0e : (Frozen.ofStage d.cG.cap d.pd d.j).s 0 = Readout.tiltS d.pd 0 := rfl
    rw [hs0e] at hlo hhi hs00
    rw [abs_le]
    exact ⟨by linarith [mul_nonneg hst.hcG.b1_vthOldLo_nonneg hs00,
                mul_nonneg hst.hcG.b1_vthOldHi_nonneg hs00], hhi⟩
  have hb :=
      AffineCore.StageAnalysis.OldStrainDriftAlongStatement.c3d_abs_acoef_slope_le d.pd.pr.eta
      (Readout.stageSetup d.pd d.j).P s (x s) i (hz2 i le_rfl)
    (fun l hl ↦ hz2 l hl.le) (hP s hsI i hi) hB0
    (capA := fun l ↦ (1 + d.cG.box.aOldA) * (Frozen.ofStage d.cG.cap d.pd d.j).sig l ^ 2)
    (capθ := fun l ↦ tiltSumBetween d.cG d.pd d.j l i)
    (capΩ := omOldAbs d.cG * (Frozen.ofStage d.cG.cap d.pd d.j).sig i)
    (Alo := (1 - d.cG.box.aOldA) * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ^ 2)
    (mul_pos (by linarith) hσ2) ?_ ?_ ?_ ?_ (RecoverGParentCore.abs_Omega_old_le hσ hΩb) ?_
  · refine hb.trans (le_of_eq ?_)
    rfl
  · intro l _
    have h := RecoverGParentCore.eta_mem_unit hst.hP
      ((Readout.stageSetup d.pd d.j).P.Gam l * (s - (Readout.stageSetup d.pd d.j).P.tin l))
    have e : Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s l =
        d.P.eta ((Readout.stageSetup d.pd d.j).P.Gam l *
          (s - (Readout.stageSetup d.pd d.j).P.tin l)) := rfl
    rw [e, abs_le]
    exact ⟨by linarith [h.1], h.2⟩
  · intro l hl
    have : l.val + 2 ≤ d.j := by have : l.val < i.val := hl; omega
    unfold Readings.Aamp
    exact mul_nonneg (mul_nonneg (v9t_nlay_pos d hst l).le (norm_nonneg _)) (hP s hsI l this).le
  · intro l hl
    have hl2 : l.val + 2 ≤ d.j := by have : l.val < i.val := hl; omega
    have h := (hold s hsI l hl2).2.2
    unfold ampRatio at h
    have hσl : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig l ^ 2 := by
      have := hpos.sig_pos l (by omega); positivity
    rwa [div_le_iff₀ hσl] at h
  · intro l hl
    exact (RecoverGParent.thetaIdx_window_of d hst hcb (hass s hsI) l i hl.le hip).2
  · unfold ampRatio at hlo
    rwa [le_div_iff₀ hσ2] at hlo

/-- The combined rate `rhoRateAt + v9tLogPRateFine` of an older gradient ratio is nonnegative. -/
theorem v9t_rate_nonneg (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    0 ≤ rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i := by
  have hpos := frozen_pos_of_standing hst d.cG.cap
  have hvth := hst.hcG.b1_vthOldHi_nonneg
  have hom : 0 ≤ omOldAbs d.cG := by unfold omOldAbs; exact le_max_of_le_left (abs_nonneg _)
  have hs : ∀ l : Fin (d.j + 1), 0 ≤ Readout.tiltS d.pd l.val := fun l ↦ (hpos.s_pos l).le
  have hσ : ∀ l : Fin (d.j + 1), l.val + 1 ≤ d.j → 0 ≤ Readout.sigma d.pd l.val :=
    fun l hl ↦ (hpos.sig_pos l hl).le
  have ha0 := v9t_aOldA_nonneg d hst
  have ha1 := v9t_aOldA_lt_one d hst
  have hA0 : 0 ≤ (Readout.stageSetup d.pd d.j).P.A0 := by
    unfold LeafData.pd
    rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]
    linarith [hst.hP.one_le_A0]
  refine add_nonneg ?_ ?_
  · unfold rhoRateAt tiltSumBetween
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · refine mul_nonneg (mul_nonneg zero_le_one (mul_nonneg hom (hσ k ?_)))
          (Finset.sum_nonneg fun l _ ↦ ?_)
      · have : k.val < i.val := hk
        omega
      · split_ifs
        · exact mul_nonneg hvth (hs l)
        · exact le_rfl
    · exact le_rfl
  · unfold v9tLogPRateFine
    have htsb : ∀ k' : Fin (d.j + 1), 0 ≤ tiltSumBetween d.cG d.pd d.j k' i := fun k' ↦ by
      unfold tiltSumBetween
      exact Finset.sum_nonneg fun l' _ ↦ by
        split_ifs
        · exact mul_nonneg hvth (hs l')
        · exact le_rfl
    refine div_nonneg (mul_nonneg
        (add_nonneg (mul_nonneg hA0 (add_nonneg (mul_nonneg hvth (hs 0)) (htsb 0)))
      (Finset.sum_nonneg fun l _ ↦ ?_)) (mul_nonneg hom (hσ i (by omega)))) ?_
    · split_ifs
      · refine mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ?_
        unfold tiltSumBetween
        exact Finset.sum_nonneg fun l' _ ↦ by
          split_ifs
          · exact mul_nonneg hvth (hs l')
          · exact le_rfl
      · exact le_rfl
    · exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Arithmetic of the budgets: if `u + 2v ≤ K`, `K + c ≤ A ≤ 1/4` and `u, v, c ≥ 0`, then
`(1 + u) e^v ≤ 1 + A` and `1 - c - u ≥ 0`. -/
private theorem v9t_exp_budget {u v K A c : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : u + 2 * v ≤ K)
    (hKA : K + c ≤ A) (hc : 0 ≤ c) (hA : A ≤ 1 / 4) : 0 ≤ 1 - c - u ∧
    (1 + u) * Real.exp v ≤ 1 + A :=
  ⟨by linarith, (AffineCore.StageAnalysis.OldStrainDriftAlongStatement.c3d_exp_budget
    hu0 hv0 huv hKA hc hA).2⟩

/-- For an old layer, the amplitude drift since its landing plus twice the rate-times-horizon budget
fits inside the amplitude hold allowance. -/
theorem v9t_aOld_rate_budget (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j)
    (hi1 : 1 ≤ i.val) :
    0 ≤ d.L.kARate * d.S.sTilt d.P d.N1 d.k (i.val + 1) * d.S.sigma i.val *
      (d.S.tIn (d.j + 1) - d.S.tIn (i.val + 2)) ∧
      0 ≤ (rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
        (Readout.stageSetup d.pd d.j).inp.horizon ∧
      d.L.kARate * d.S.sTilt d.P d.N1 d.k (i.val + 1) * d.S.sigma i.val *
        (d.S.tIn (d.j + 1) - d.S.tIn (i.val + 2)) +
          2 * ((rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
            (Readout.stageSetup d.pd d.j).inp.horizon) +
          d.L.kClock * d.epsS ≤ d.L.kAmpHold * d.epsS := by
  have hip : i ≤ prevIdx d.j := by simp [Fin.le_def, prevIdx]; omega
  have hε0 := hst.hεs.le
  have hε4 : d.epsS ≤ 1 / 4 :=
    hst.hsmall.epss_le_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hσ : 0 < d.S.sigma i.val := hst.sigma_pos (i := i.val) (by omega)
  have hσ' : 0 < d.S.sigma (i.val + 1) := hst.sigma_pos (i := i.val + 1) (by omega)
  obtain ⟨hs0, hsε, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 1)
      (by omega) (by omega)
  have hsep := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sigma_sep d hst (i.val + 1)
      (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hsep
  have hel := v9t_sched_elapsed d hst (i.val + 2) (by omega) (by omega)
  rw [show i.val + 2 - 2 = i.val by omega, le_div_iff₀ hσ] at hel
  have hh := v9t_horizon_nonneg d hst
  have hrho := v9t_rhoRateAt_le d hst i hip
  have hlogP := v9t_logPRateFine_le d hst i hi
  have hdomA := hst.hDom.kARate_dom
  have hdomH := hst.hDom.kAmpHold_dom2
  have hdomR := hst.hDom.kRhoRate_dom
  have hkR : 0 ≤ d.L.kRhoRate := hst.hL.kRhoRate_pos.le
  have hkL : 0 ≤ d.L.kLogPRate := hst.hL.kLogPRate_pos.le
  have hkA : 0 ≤ d.L.kARate := by linarith
  set σ := d.S.sigma i.val
  set σ' := d.S.sigma (i.val + 1)
  set s := d.S.sTilt d.P d.N1 d.k (i.val + 1)
  set Δ := d.S.tIn (d.j + 1) - d.S.tIn (i.val + 2) with hΔdef
  set h := (Readout.stageSetup d.pd d.j).inp.horizon
  set D := rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i with hD
  have hD0 : 0 ≤ D := by rw [hD]; exact v9t_rate_nonneg d hst i hi
  have hDle : D ≤ (d.L.kRhoRate + d.L.kLogPRate) * (σ * s) := by
    have h1 : rhoRateAt d.cG d.pd d.j i ≤ d.L.kRhoRate * (σ * s) := by
      refine hrho.trans ?_
      have : 0 ≤ σ * s := mul_nonneg hσ.le hs0.le
      nlinarith
    have h2 : v9tLogPRateFine d.cG d.pd d.j i ≤ d.L.kLogPRate * (σ * s) := by
      refine hlogP.trans ?_
      have hq : σ ^ 2 * s / σ' ≤ σ * s := by
        rw [div_le_iff₀ hσ']
        have : σ ≤ σ' := by nlinarith
        nlinarith [mul_nonneg hσ.le hs0.le]
      exact mul_le_mul_of_nonneg_left hq hkL
    rw [hD]; linarith
  set u := d.L.kARate * s * σ * Δ with hu
  set v := D * h
  set K := d.L.kARate * d.W.CT * d.epsS with hK
  have hv0 : 0 ≤ v := mul_nonneg hD0 hh
  have hΔh : 0 ≤ Δ + h := by
    have := CloseCarry.tIn_le_tIn hst.hH (i.val + 2) (d.j + 1) (by omega) (by omega) le_rfl
    rw [hΔdef]; linarith
  have hel' : σ * (Δ + h) ≤ d.W.CT := by rw [mul_comm]; exact hel
  have hspan : s * (σ * (Δ + h)) ≤ d.epsS * d.W.CT := mul_le_mul hsε hel' (mul_nonneg hσ.le hΔh) hε0
  have hσsh : 0 ≤ σ * s * h := mul_nonneg (mul_nonneg hσ.le hs0.le) hh
  have huv : u + 2 * v ≤ K := by
    have h1a : D * h ≤ (d.L.kRhoRate + d.L.kLogPRate) * (σ * s) * h :=
      mul_le_mul_of_nonneg_right hDle hh
    have h1b : 2 * (d.L.kRhoRate + d.L.kLogPRate) * (σ * s * h) ≤ d.L.kARate * (σ * s * h) :=
      mul_le_mul_of_nonneg_right hdomA hσsh
    have h3 : d.L.kARate * (s * (σ * (Δ + h))) ≤ d.L.kARate * (d.epsS * d.W.CT) :=
      mul_le_mul_of_nonneg_left hspan hkA
    linarith
  have hKle : K + d.L.kClock * d.epsS ≤ d.L.kAmpHold * d.epsS := by
    have := mul_le_mul_of_nonneg_right hdomH hε0
    rw [hK]; linarith
  have hΔ0 : 0 ≤ Δ := by
    have := CloseCarry.tIn_le_tIn hst.hH (i.val + 2) (d.j + 1) (by omega) (by omega) le_rfl
    rw [hΔdef]; linarith
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (mul_nonneg (mul_nonneg hkA hs0.le) hσ.le) hΔ0
  exact ⟨hu0, hv0, by linarith only [huv, hKle]⟩

/-- For an older layer `1 ≤ i ≤ j - 2`, with `Δ = tIn - tB (i + 1)`, the landed floor
`1 - aTolLand - aRate Δ` is nonnegative and the upper anchor `1 + aRate Δ` of the gradient ratio,
grown by `exp((rhoRateAt + logPRateFine) · horizon)`, is at most `1 + aOldR`. -/
theorem v9t_aOld_budget_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j)
    (hi1 : 1 ≤ i.val) :
    0 ≤ 1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) ∧
    (1 + d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1))) *
        Real.exp ((rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
          (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      1 + d.cG.box.aOldR := by
  obtain ⟨-, -, -, hTol, hRate⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, -, -, hR⟩ := v9t_box_letters d hst
  rw [hTol, hRate (i.val + 1) (by omega), hR]
  have htB : d.S.tB (i.val + 1) = d.S.tIn (i.val + 2) :=
    (hst.hH.times (i.val + 1) (by omega) (by omega)).2.2.2
  rw [htB, show i.val + 1 - 1 = i.val by omega]
  obtain ⟨hu0, hv0, hb⟩ := v9t_aOld_rate_budget d hst i hi hi1
  have hA4 : d.L.kAmpHold * d.epsS ≤ 1 / 4 :=
    hst.hsmall.ampHold_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hmain := v9t_exp_budget hu0 hv0 le_rfl (by linarith only [hb])
      (mul_nonneg hst.hL.kClock_pos.le hst.hεs.le) hA4
  exact ⟨by linarith only [hmain.1], hmain.2⟩

/-- The rate `rhoRateAt` of the base layer is `0`. -/
private theorem v9t_rhoRateAt_zero (d : LeafData) : rhoRateAt d.cG d.pd d.j 0 = 0 := by
  unfold rhoRateAt
  exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (Fin.not_lt_zero k)]

/-- The two bounds of `v9t_aOld_budget_of` for the first layer `i = 0`, given the form of `aRate` at
stage 1 and `j ≥ 2`. -/
private theorem v9t_aOld_budget_one (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j)
    (haRe : d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) 1 = d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 *
      d.S.sigma 0 ^ 2 / d.S.sigma 1) :
    0 ≤ 1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (0 + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (0 + 1)) ∧
    (1 + d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (0 + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (0 + 1))) *
        Real.exp ((rhoRateAt d.cG d.pd d.j 0 + v9tLogPRateFine d.cG d.pd d.j 0) *
          (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      1 + d.cG.box.aOldR := by
  obtain ⟨-, -, -, hTol, -⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, -, -, hR⟩ := v9t_box_letters d hst
  rw [zero_add, hTol, haRe, hR, v9t_rhoRateAt_zero, zero_add]
  have htB : d.S.tB 1 = d.S.tIn 2 := (hst.hH.times 1 le_rfl (by omega)).2.2.2
  rw [htB]
  have hε0 := hst.hεs.le
  have hε14 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ0 : 0 < d.S.sigma 0 := hst.sigma_pos (i := 0) (by omega)
  have hσ1 : 0 < d.S.sigma 1 := hst.sigma_pos (i := 1) (by omega)
  have hs1 : 0 ≤ d.S.sTilt d.P d.N1 d.k 1 := by
    have := (frozen_pos_of_standing hst d.cG.cap).s_pos 0
    rw [show (Frozen.ofStage d.cG.cap d.pd d.j).s 0 = Readout.tiltS d.pd 0 from rfl,
        GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d 0] at this
    exact this.le
  have hs1le : d.S.sTilt d.P d.N1 d.k 1 ≤ 1 := by
    change stageTilt d.P 1 _ _ _ ≤ 1
    unfold stageTilt; rw [ite_eq_left (by omega)]; exact hst.hP.sStar_lt_one.le
  have hsep1 : d.S.sigma 0 ≤ d.epsS * d.S.sigma 1 := by
    have := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sigma_sep d hst 1 le_rfl (by omega)
    rwa [Nat.sub_self] at this
  have hel := v9t_sched_elapsed d hst 2 le_rfl (by omega)
  rw [show 2 - 2 = 0 by rfl, le_div_iff₀ hσ0] at hel
  have hh := v9t_horizon_nonneg d hst
  have hlogP := v9t_logPRateFine_le d hst 0 (by simp; omega)
  simp only [Fin.val_zero, zero_add] at hlogP
  have hdomA := hst.hDom.kARate_dom
  have hdomH := hst.hDom.kAmpHold_dom2
  have hamp := hst.hsmall.ampHold_eps
  have hkC : 0 ≤ d.L.kClock := hst.hL.kClock_pos.le
  have hkA : 0 ≤ d.L.kARate := hst.hL.kARate_pos.le
  have hkR : 0 ≤ d.L.kRhoRate := hst.hL.kRhoRate_pos.le
  have hΔ0 : 0 ≤ d.S.tIn (d.j + 1) - d.S.tIn 2 := by
    have := CloseCarry.tIn_le_tIn hst.hH 2 (d.j + 1) (by omega) (by omega) le_rfl; linarith
  set w := d.S.sTilt d.P d.N1 d.k 1 * (d.S.sigma 0 ^ 2 / d.S.sigma 1) with hw
  have hw0 : 0 ≤ w := mul_nonneg hs1 (div_nonneg (sq_nonneg _) hσ1.le)
  set Δ := d.S.tIn (d.j + 1) - d.S.tIn 2
  set h := (Readout.stageSetup d.pd d.j).inp.horizon
  set u := d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1 * Δ with hu
  set v := v9tLogPRateFine d.cG d.pd d.j 0 * h with hv
  have hue : u = d.L.kARate * w * Δ := by rw [hu, hw]; ring
  have hu0 : 0 ≤ u := by rw [hue]; exact mul_nonneg (mul_nonneg hkA hw0) hΔ0
  have hrate0 : 0 ≤ v9tLogPRateFine d.cG d.pd d.j 0 := by
    have := v9t_rate_nonneg d hst 0 (by simp; omega); rwa [v9t_rhoRateAt_zero, zero_add] at this
  have hv0 : 0 ≤ v := mul_nonneg hrate0 hh
  set K := d.L.kARate * d.W.CT * d.epsS with hK
  have h2v : 2 * v ≤ d.L.kARate * w * h := by
    have h1 : v9tLogPRateFine d.cG d.pd d.j 0 ≤ d.L.kLogPRate * w :=
      hlogP.trans (le_of_eq (by rw [hw]; ring))
    have h1' := mul_le_mul_of_nonneg_right h1 hh
    have h3 : 2 * d.L.kLogPRate * (w * h) ≤ d.L.kARate * (w * h) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hw0 hh)
    rw [hv]; linear_combination 2 * h1' + h3
  have huv : u + 2 * v ≤ K := by
    have hspan : w * (Δ + h) ≤ d.epsS * d.W.CT := by
      have hq : d.S.sigma 0 / d.S.sigma 1 ≤ d.epsS := by rw [div_le_iff₀ hσ1]; exact hsep1
      have hq0 : 0 ≤ d.S.sigma 0 / d.S.sigma 1 := div_nonneg hσ0.le hσ1.le
      have hΔh : 0 ≤ Δ + h := add_nonneg hΔ0 hh
      have e2 : w * (Δ + h) = d.S.sTilt d.P d.N1 d.k 1 *
          ((d.S.sigma 0 / d.S.sigma 1) * ((Δ + h) * d.S.sigma 0)) := by
        ring
      rw [e2]
      have h4 : (d.S.sigma 0 / d.S.sigma 1) * ((Δ + h) * d.S.sigma 0) ≤ d.epsS * d.W.CT :=
        mul_le_mul hq hel (mul_nonneg hΔh hσ0.le) hε0
      calc d.S.sTilt d.P d.N1 d.k 1 * ((d.S.sigma 0 / d.S.sigma 1) * ((Δ + h) * d.S.sigma 0))
          ≤ 1 * (d.epsS * d.W.CT) :=
            mul_le_mul hs1le h4 (mul_nonneg hq0 (mul_nonneg hΔh hσ0.le)) zero_le_one
        _ = d.epsS * d.W.CT := one_mul _
    have h4 : d.L.kARate * (w * (Δ + h)) ≤ d.L.kARate * (d.epsS * d.W.CT) :=
      mul_le_mul_of_nonneg_left hspan hkA
    have h5 : d.L.kARate * (d.epsS * d.W.CT) = K := by rw [hK]; ring
    have e3 : u + d.L.kARate * w * h = d.L.kARate * (w * (Δ + h)) := by rw [hue]; ring
    linarith only [h2v, e3, h4, h5]
  have hKle : K + d.L.kClock * d.epsS ≤ d.L.kAmpHold * d.epsS := by
    have := mul_le_mul_of_nonneg_right hdomH hε0
    rw [hK]; linear_combination this
  have hA4 : d.L.kAmpHold * d.epsS ≤ 1 / 4 := hamp.trans hε14
  have hmain := v9t_exp_budget hu0 hv0 huv hKle (mul_nonneg hkC hε0) hA4
  exact ⟨by linarith [hmain.1], hmain.2⟩

/-- Along a generic growth run the vorticity of an older layer stays below `OmOldHiR σ` and its
gradient ratio below `1 + aOldR`. -/
private theorem v9t_omA_upper_of (d : LeafData) (hst : GenStanding d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (k : Fin (d.j + 1)) (hk : k.val + 2 ≤ d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    (x t).Omega k ≤ d.cG.box.OmOldHiR * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) k ≤
        1 + d.cG.box.aOldR :=
  ⟨(v9t_omegaOld_window_of d hst hc hrun k hk
    (v9t_omOld_anchor_of d hst k hk)
      le_rfl (v9t_omOld_hi_of d hst k hk) ht).2,
    (v9t_aratioOld_window_of d hst hc hrun k hk (v9t_nlay_pos d hst k) (v9t_aOldA_lt_one d hst)
      (v9t_rate_nonneg d hst k hk) (fun _ ht ↦
        rhoDriftAt_abs_le_of d hst (RecoverGTop.chartBudgetG_of_standing d hst) hrun k
        (by simp [Fin.le_def, prevIdx]; omega) ht)
      (fun _ ht ↦ v9t_logP_drift_of d hst hrun k hk ht)
      (v9t_aOld_anchor_of d hst k hk)
      (if h0 : k.val = 0 then by
          have e : k = 0 := Fin.ext h0
          subst e; exact (v9t_aOld_budget_one d hst (by simp at hk; omega) (v9t_aRate_one d hst)).1
        else (v9t_aOld_budget_of d hst k hk (Nat.one_le_iff_ne_zero.mpr h0)).1)
      le_rfl
      (if h0 : k.val = 0 then by
          have e : k = 0 := Fin.ext h0
          subst e; exact (v9t_aOld_budget_one d hst (by simp at hk; omega) (v9t_aRate_one d hst)).2
        else (v9t_aOld_budget_of d hst k hk (Nat.one_le_iff_ne_zero.mpr h0)).2) ht).2⟩

/-- The upper recovery of every growth box `n ≥ 9` along a generic growth run. -/
theorem v9t_main (d : LeafData) (hst : GenStanding d) {n : ℕ} (h9 : 9 ≤ n)
    (hn : n < ((recordOf d).growth d.pd d.j).length)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).f (x t) ≤
      (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).hi' := by
  have hj := hst.one_le
  rcases v9t_get_cases d.cG d.pd d.j _ (RecoverGParent.recordOf_growth_eq d d.pd hj) hn h9 with
    ⟨hi, e⟩ | ⟨_, hi, e⟩ | ⟨_, hi, e⟩
  · rw [e]
    have hkv : (layerIdx d.j (n - 9)).val = n - 9 := layerIdx_val (by omega)
    have hk : (layerIdx d.j (n - 9)).val + 2 ≤ d.j := by rw [hkv]; omega
    change (x t).Omega (layerIdx d.j (n - 9)) ≤
      d.cG.box.OmOldHiR * (Frozen.ofStage d.cG.cap d.pd d.j).sig (layerIdx d.j (n - 9))
    exact (v9t_omA_upper_of d hst hc hrun _ hk ht).1
  · rw [e]
    have hkv : (layerIdx d.j (n - 9 - (d.j - 1))).val = n - 9 - (d.j - 1) := layerIdx_val (by omega)
    have hk : (layerIdx d.j (n - 9 - (d.j - 1))).val + 2 ≤ d.j := by rw [hkv]; omega
    change ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
        (layerIdx d.j (n - 9 - (d.j - 1))) ≤ 1 + d.cG.box.aOldR
    exact (v9t_omA_upper_of d hst hc hrun _ hk ht).2
  · rw [e]
    have hkv : (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1)))).val =
        n - 9 - ((d.j - 1) + (d.j - 1)) :=
      layerIdx_val (by omega)
    have hk : (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1)))).val + 1 ≤ d.j := by rw [hkv]; omega
    change relTilt (Readout.stageSetup d.pd d.j).P (x t)
        (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1)))) ≤
      d.cG.box.vthOldHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s
        (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1))))
    exact v9t_vthOld_upper_of d hst hrun _ hk ht

end GrowthOlderLayersUpperStatement

/-- For every growth box index `n ≥ 9` and every generic stage, a growth-phase solution in the
assumed bands keeps the observable `n` below its recovered upper edge. -/
theorem GrowthOlderLayersUpperStatement.proof : GrowthOlderLayersUpperStatement := by
  intro n h9 d hst hn c hc x hx hx0 hass t ht
  exact Leaves.GrowthOlderLayersUpperStatement.v9t_main d hst h9 hn hc ⟨hx, hx0, hass⟩ ht

end AffineCore.Leaves

end
