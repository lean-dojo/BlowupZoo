/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.HittingWindow
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Leaves.ConstsOfLetters
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.Bridge
public import AffineCore.Skeleton.Framework.StageAux.CarriedDrift
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# The older growth boxes and their starting values

The growth list of stage `j` has `9 + (j - 1) + (j - 1) + j` entries (`v9t_length`): after the nine
boxes of the top two layers and `ψ` come the vorticities, then the gradient ratios of the layers
below the previous one, then the relative tilts of all layers below the top (`v9t_get_cases`).
Along a generic growth run the older vorticities and gradient ratios keep windows set by their
starting bands (`v9t_omegaOld_window_of`, `v9t_aratioOld_window_of`), and at the start of the stage
they sit in the bands their landing left (`v9t_omOld_anchor_of`, `v9t_aOld_anchor_of`). The rate
`v9tLogPRateFine` bounds the drift of `log(-Θ_i)`, and the relative tilts never exceed their value
at planting (`v9t_relTilt_upper_of`).
-/

public section

noncomputable section

open Set


namespace AffineCore.Leaves

namespace GrowthOlderLayersUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.GrowthRates
  Skeleton.StageAux.RecoverGParentCore Skeleton.StageAux.RecoverGParent
  Protocol Protocol.StageSetup Protocol.StageSetup.Boxes

/-- The growth list of stage `j` has `9 + (j - 1) + (j - 1) + j` boxes. -/
theorem v9t_length (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    (growthList c pd j).length = 9 + ((j - 1) + (j - 1) + j) := by
  rw [growthList_literal]
  simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range]

/-- Entry `n` with `9 ≤ n < 9 + (j - 1)` of the growth list is the vorticity box of layer
`n - 9`. -/
theorem v9t_get_omOld (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) {n : ℕ}
    (hn : n < (growthList c pd j).length) (h9 : 9 ≤ n) (hr : n - 9 < j - 1) :
    (growthList c pd j).get ⟨n, hn⟩ = specOmOld c pd j (n - 9) := by
  have e : (growthList c pd j)[n]? = some (specOmOld c pd j (n - 9)) := by
    rw [growthList_literal, List.getElem?_append_right (by simp; omega), List.append_assoc,
      List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_range (by simp; omega)]
    simp
  rw [List.get_eq_getElem]
  exact (List.getElem_eq_iff hn).2 e

/-- The next `j - 1` entries of the growth list are the gradient ratio boxes of the older layers. -/
theorem v9t_get_aOld (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) {n : ℕ}
    (hn : n < (growthList c pd j).length) (h1 : j - 1 ≤ n - 9) (h2 : n - 9 < (j - 1) + (j - 1)) :
    (growthList c pd j).get ⟨n, hn⟩ = specAOld c pd j (n - 9 - (j - 1)) := by
  have e : (growthList c pd j)[n]? = some (specAOld c pd j (n - 9 - (j - 1))) := by
    rw [growthList_literal, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp
  rw [List.get_eq_getElem]
  exact (List.getElem_eq_iff hn).2 e

/-- The last `j` entries of the growth list are the relative tilt boxes of the layers below the
top. -/
theorem v9t_get_vthOld (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) {n : ℕ}
    (hn : n < (growthList c pd j).length) (h9 : 9 ≤ n) (h1 : (j - 1) + (j - 1) ≤ n - 9) :
    (growthList c pd j).get ⟨n, hn⟩ = specVthOld c pd j (n - 9 - ((j - 1) + (j - 1))) ∧
      n - 9 - ((j - 1) + (j - 1)) < j := by
  have hlen := v9t_length c pd j
  refine ⟨?_, by omega⟩
  have e : (growthList c pd j)[n]? = some (specVthOld c pd j (n - 9 - ((j - 1) + (j - 1)))) := by
    rw [growthList_literal, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_map,
        List.getElem?_range (by simp; omega)]
    simp
  rw [List.get_eq_getElem]
  exact (List.getElem_eq_iff hn).2 e

/-- Every entry `n ≥ 9` of the growth list is an older vorticity box, an older gradient ratio box or
a relative tilt box, with its layer index. -/
theorem v9t_get_cases (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (L : List (BoxSpec j))
    (hL : L = growthList c pd j) {n : ℕ} (hn : n < L.length) (h9 : 9 ≤ n) :
    (n - 9 < j - 1 ∧ L.get ⟨n, hn⟩ = specOmOld c pd j (n - 9)) ∨
    (j - 1 ≤ n - 9 ∧ n - 9 - (j - 1) < j - 1 ∧ L.get ⟨n, hn⟩ = specAOld c pd j (n - 9 - (j - 1))) ∨
    ((j - 1) + (j - 1) ≤ n - 9 ∧ n - 9 - ((j - 1) + (j - 1)) < j ∧
      L.get ⟨n, hn⟩ = specVthOld c pd j (n - 9 - ((j - 1) + (j - 1)))) := by
  subst hL
  rcases Nat.lt_or_ge (n - 9) (j - 1) with h | h
  · exact Or.inl ⟨h, v9t_get_omOld c pd j hn h9 h⟩
  rcases Nat.lt_or_ge (n - 9) ((j - 1) + (j - 1)) with h' | h'
  · exact Or.inr (Or.inl ⟨h, by omega, v9t_get_aOld c pd j hn h h'⟩)
  · obtain ⟨e, hi⟩ := v9t_get_vthOld c pd j hn h9 h'
    exact Or.inr (Or.inr ⟨h', hi, e⟩)

/-- Along a generic growth run, the vorticity of an older layer `k ≤ j - 2` that starts in
`[A_lo, A_hi]` stays in `[lo', hi']` whenever `lo' ≤ A_lo - r h` and `A_hi + r h ≤ hi'`, with
`r = c3_omOldRate` its rate and `h` the horizon. -/
theorem v9t_omegaOld_window_of (d : LeafData) (hst : GenStanding d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (k : Fin (d.j + 1)) (hk : k.val + 2 ≤ d.j)
    {Alo Ahi : ℝ}
    (hanch : Alo ≤ (Readout.stageSetup d.pd d.j).x0.Omega k ∧
      (Readout.stageSetup d.pd d.j).x0.Omega k ≤ Ahi)
    {lo' hi' : ℝ}
    (hbud_lo : lo' ≤ Alo - CarriedDrift.c3_omOldRate d.cG d.pd d.j k *
      (Readout.stageSetup d.pd d.j).inp.horizon)
    (hbud_hi : Ahi + CarriedDrift.c3_omOldRate d.cG d.pd d.j k *
      (Readout.stageSetup d.pd d.j).inp.horizon ≤ hi')
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    lo' ≤ (x t).Omega k ∧ (x t).Omega k ≤ hi' := by
  have haOld : 0 ≤ d.cG.box.aOldA := hst.hcG.b1c_aOldA_nonneg
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k :=
    (frozen_pos_of_standing hst d.cG.cap).sig_pos k (by omega)
  have hkp : k ≤ prevIdx d.j := by simp [Fin.le_def, prevIdx]; omega
  have hbox : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      |tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j)| ≤
          d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ∧
        (1 - d.cG.box.aOldA ≤ ampRatio (Readout.stageSetup d.pd d.j).P
            (Frozen.ofStage d.cG.cap d.pd d.j).sig (x s) k ∧
          ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x s) k ≤
            1 + d.cG.box.aOldA) := by
    intro s hs
    have h := hass s (Ioo_subset_Icc_self hs)
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨hprev, -, -, -, -, -, -, -, -, hold, -⟩ := h
    exact ⟨abs_le.2 hprev, (hold k hk).2⟩
  have htin : (Readout.stageSetup d.pd d.j).tin ∈ Icc (Readout.stageSetup d.pd d.j).tin c :=
    ⟨le_rfl, hc.1⟩
  have hφcap0 : 0 ≤ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      oldTiltSum d.cG d.pd d.j k := by
    have h := hass _ htin
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    have := oldTiltSum_nonneg d.cG d.pd d.j k hst.hcG.b1_vthOldHi_nonneg
      (fun l _ ↦ (frozen_pos_of_standing hst d.cG.cap).s_pos l)
    linarith
  have hdrift := CarriedDrift.c3_Omega_drift hx k (Acap := (1 + d.cG.box.aOldA) *
      (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2)
    (φcap := d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      oldTiltSum d.cG d.pd d.j k)
    ?hz ?hA ?hφ t ht
  case hz =>
    intro s hs
    exact RecoverG.Readings.zeta_ne_zero_of_lt _ _ k hth0.len
        (hx.mem s (Ioo_subset_Icc_self hs) k).2.1
  case hA =>
    intro s hs
    obtain ⟨-, hlo, hhi⟩ := hbox s hs
    unfold ampRatio at hlo hhi
    have hσ2 : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2 := by positivity
    rw [le_div_iff₀ hσ2] at hlo
    rw [div_le_iff₀ hσ2] at hhi
    rw [abs_le]
    constructor
    · nlinarith
    · linarith
  case hφ =>
    intro s hs
    obtain ⟨hprev, -⟩ := hbox s hs
    have hθ := RecoverGParent.thetaIdx_prev_window_of d hst
        (RecoverGTop.chartBudgetG_of_standing d hst)
      (hass s (Ioo_subset_Icc_self hs)) k hkp
    have e : tiltChart (Readout.stageSetup d.pd d.j).P (x s) k =
        tiltChart (Readout.stageSetup d.pd d.j).P (x s) (prevIdx d.j) -
          OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) k (prevIdx d.j) := by
      unfold OldStrainState.thetaIdx; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add hprev hθ.2)
  have hlen : t - (Readout.stageSetup d.pd d.j).tin ≤
      (Readout.stageSetup d.pd d.j).inp.horizon := by
    have h2 := hc.2
    unfold Protocol.StageSetup.thor at h2
    linarith [ht.2]
  have hR0 : 0 ≤ CarriedDrift.c3_omOldRate d.cG d.pd d.j k := by
    unfold CarriedDrift.c3_omOldRate
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hφcap0
  have hRh : CarriedDrift.c3_omOldRate d.cG d.pd d.j k * (t - (Readout.stageSetup d.pd d.j).tin) ≤
      CarriedDrift.c3_omOldRate d.cG d.pd d.j k * (Readout.stageSetup d.pd d.j).inp.horizon :=
    mul_le_mul_of_nonneg_left hlen hR0
  have hd : |(x t).Omega k - (Readout.stageSetup d.pd d.j).x0.Omega k| ≤
      CarriedDrift.c3_omOldRate d.cG d.pd d.j k * (t - (Readout.stageSetup d.pd d.j).tin) := by
    rw [← hx0]; exact hdrift
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  constructor
  · linarith [hanch.1]
  · linarith [hanch.2]

/-- Along a generic growth run, the gradient ratio of an older layer `k ≤ j - 2` that starts in
`[A_lo, A_hi]` with `A_lo ≥ 0`, and whose `ρ` and `log P` drift at rates `Rρ` and `Rp`, stays in
`[lo', hi']` whenever `lo' ≤ A_lo e^{-(Rρ+Rp) h}` and `A_hi e^{(Rρ+Rp) h} ≤ hi'`. -/
theorem v9t_aratioOld_window_of (d : LeafData) (hst : GenStanding d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (k : Fin (d.j + 1)) (hk : k.val + 2 ≤ d.j)
    (hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay k) (haOld : d.cG.box.aOldA < 1)
    {Rρ Rp Alo Ahi : ℝ} (hR0 : 0 ≤ Rρ + Rp)
    (hρ : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) k -
          Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 k| ≤
        Rρ * (t - (Readout.stageSetup d.pd d.j).tin))
    (hlogP : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      |Real.log (Readings.Pamp (x t) k / Readings.Pamp (Readout.stageSetup d.pd d.j).x0 k)| ≤
        Rp * (t - (Readout.stageSetup d.pd d.j).tin))
    (hanch : Alo ≤ ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
        (Readout.stageSetup d.pd d.j).x0 k ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
        (Readout.stageSetup d.pd d.j).x0 k ≤ Ahi) (hAlo : 0 ≤ Alo)
    {lo' hi' : ℝ}
    (hbud_lo : lo' ≤ Alo * Real.exp (-((Rρ + Rp) * (Readout.stageSetup d.pd d.j).inp.horizon)))
    (hbud_hi : Ahi * Real.exp ((Rρ + Rp) * (Readout.stageSetup d.pd d.j).inp.horizon) ≤ hi')
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    lo' ≤ ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) k ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) k ≤
          hi' := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k :=
    (frozen_pos_of_standing hst d.cG.cap).sig_pos k (by omega)
  have htin : (Readout.stageSetup d.pd d.j).tin ∈ Icc (Readout.stageSetup d.pd d.j).tin c :=
    ⟨le_rfl, hc.1⟩
  have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k ≠ 0 := fun s hs ↦
    RecoverG.Readings.zeta_ne_zero_of_lt _ _ k hth0.len (hx.mem s hs k).2.1
  have hP : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c, 0 < Readings.Pamp (x s) k := by
    intro s hs
    have h := hass s hs
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := h
    exact CarriedDrift.c3_Pamp_pos _ _ (x s) k haOld hσ hN (hold k hk).2.1
  have hlen : t - (Readout.stageSetup d.pd d.j).tin ≤
      (Readout.stageSetup d.pd d.j).inp.horizon := by
    have h2 := hc.2
    unfold Protocol.StageSetup.thor at h2
    linarith [ht.2]
  have hw := CarriedDrift.c3_ampRatio_window (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j).sig
    (Readout.stageSetup d.pd d.j).x0 (x t) k (by rw [← hx0]; exact hζ _ htin) (hζ t ht)
    (by rw [← hx0]; exact hP _ htin) (hP t ht) hanch hAlo (hρ t ht) (hlogP t ht)
  have hexp : (Rρ * (t - (Readout.stageSetup d.pd d.j).tin) +
      Rp * (t - (Readout.stageSetup d.pd d.j).tin)) ≤
      (Rρ + Rp) * (Readout.stageSetup d.pd d.j).inp.horizon := by nlinarith
  constructor
  · calc lo' ≤ Alo * Real.exp (-((Rρ + Rp) * (Readout.stageSetup d.pd d.j).inp.horizon)) := hbud_lo
    _ ≤ Alo * Real.exp (-(Rρ * (t - (Readout.stageSetup d.pd d.j).tin) +
          Rp * (t - (Readout.stageSetup d.pd d.j).tin))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hAlo
    _ ≤ _ := hw.1
  · calc _ ≤ Ahi * Real.exp (Rρ * (t - (Readout.stageSetup d.pd d.j).tin) +
          Rp * (t - (Readout.stageSetup d.pd d.j).tin)) := hw.2
    _ ≤ Ahi * Real.exp ((Rρ + Rp) * (Readout.stageSetup d.pd d.j).inp.horizon) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (hAlo.trans (hanch.1.trans hanch.2))
    _ ≤ hi' := hbud_hi

/-- The rate bound for `log(-Θ_i)` of an older layer `i` during growth: the angle sums
`tiltSumBetween` weighted by `A₀` and by the older amplitudes `(1 + aOldA) σ_l²`, times the
vorticity bound `omOldAbs σ_i`, divided by the amplitude floor `(1 - aOldA) σ_i²`. -/
@[expose]
def v9tLogPRateFine (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ((Readout.stageSetup pd j).P.A0 * (c.box.vthOldHiA * Readout.tiltS pd 0 +
    tiltSumBetween c pd j 0 i) +
      ∑ l : Fin (j + 1), if l < i then
        (1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2 * tiltSumBetween c pd j l i else 0) *
    (omOldAbs c * Readout.sigma pd i.val) / ((1 - c.box.aOldA) * Readout.sigma pd i.val ^ 2)

/-- In standing every layer frequency is positive. -/
theorem v9t_nlay_pos (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) :
    0 < (Readout.stageSetup d.pd d.j).P.Nlay i := by
  unfold LeafData.pd
  rw [ReadoutAlong.stageSetup_P_Nlay]
  exact lt_of_lt_of_le one_pos
    (ScheduleAux.one_le_N d.P d.N1 (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le _)

/-- The assumed tolerance of the older gradient ratios is `aOldA = 2 kAmpHold εs`. -/
theorem v9t_aOldA_eq (d : LeafData) (hst : GenStanding d) :
    d.cG.box.aOldA = 2 * (d.L.kAmpHold * d.epsS) := by
  rw [hst.hcGeq]; rfl

/-- The assumed tolerance `aOldA` is nonnegative. -/
theorem v9t_aOldA_nonneg (d : LeafData) (hst : GenStanding d) : 0 ≤ d.cG.box.aOldA := by
  rw [v9t_aOldA_eq d hst]
  exact mul_nonneg zero_le_two (mul_nonneg hst.hL.kAmpHold_pos.le hst.hεs.le)

/-- The assumed tolerance `aOldA` is less than `1`. -/
theorem v9t_aOldA_lt_one (d : LeafData) (hst : GenStanding d) : d.cG.box.aOldA < 1 := by
  rw [v9t_aOldA_eq d hst]
  have h1 := hst.hsmall.ampHold_eps
  have h2 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  linarith

/-- The vorticity of layer `i + 1` of the readout at the planting time is that of the planted
state. -/
private theorem v9t_x0_Omega_eq (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) :
    d.S.Omega (i.val + 1) (d.S.tIn (d.j + 1)) = (Readout.stageSetup d.pd d.j).x0.Omega i := by
  have hidx := RecoverGParent.idx_at_tIn d hst
  unfold LeafData.pd at hidx
  unfold LeafData.S LeafData.pd
  rw [Bridge.readout_tIn_succ, Bridge.readout_Omega_eq d.W d.P d.N1 d.k hidx i,
      InitGeneric.traj_tIn_eq_x0]

/-- The gradient amplitude of layer `i + 1` of the readout at the planting time is that of the
planted state. -/
private theorem v9t_x0_Aamp_eq (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) :
    d.S.Aamp d.P d.N1 (i.val + 1) (d.S.tIn (d.j + 1)) =
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i := by
  have hidx := RecoverGParent.idx_at_tIn d hst
  unfold LeafData.pd at hidx
  unfold LeafData.S LeafData.pd
  rw [Bridge.readout_tIn_succ, Bridge.readout_Aamp_eq_Aamp d.W d.P d.N1 d.k hidx i,
      InitGeneric.traj_tIn_eq_x0,
    InitGeneric.stageOut_P_eq]

/-- The gradient scale `σ_{i+1}` of the readout is the frozen scale of layer `i`. -/
theorem v9t_sigma_eq (d : LeafData) (i : Fin (d.j + 1)) :
    d.S.sigma (i.val + 1) = (Frozen.ofStage d.cG.cap d.pd d.j).sig i := by rfl

/-- At the start of the stage the vorticity of an older layer `i ≤ j - 2` is at least `ΩLandLo σ_i`
and at most `ΩLandHi σ_i` plus its rate `omegaRate` times the time `tIn - tB (i + 2)` since the
landing of stage `i + 2`. -/
theorem v9t_omOld_anchor_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    d.C.OmegaLandLo * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ≤
      (Readout.stageSetup d.pd d.j).x0.Omega i ∧
      (Readout.stageSetup d.pd d.j).x0.Omega i ≤
        d.C.OmegaLandHi * (Frozen.ofStage d.cG.cap d.pd d.j).sig i +
          d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
            (d.S.tIn (d.j + 1) - d.S.tB (i.val + 2)) := by
  have h := InitGrowth.omega_at_tIn hst.hH (i.val + 1) (by omega) (by omega)
  rw [v9t_x0_Omega_eq d hst i, v9t_sigma_eq d i] at h
  exact h

/-- At the start of the stage the gradient ratio of an older layer `i ≤ j - 2` lies in
`[1 - aTolLand - aRate Δ, 1 + aRate Δ]`, with `Δ = tIn - tB (i + 1)` the time since its landing. -/
theorem v9t_aOld_anchor_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) ≤
        ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
          (Readout.stageSetup d.pd d.j).x0 i ∧
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
        (Readout.stageSetup d.pd d.j).x0 i ≤
        1 + d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
          (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) := by
  have h := InitGrowth.aratio_at_tIn hst.hH (i.val + 1) (by omega) (by omega)
  rw [v9t_x0_Aamp_eq d hst i, v9t_sigma_eq d i] at h
  exact h

/-- The angle sum between layer `k` and layer `i` increases with `i`. -/
theorem v9t_tiltSumBetween_mono (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (k ip i : Fin (d.j + 1)) (hip : ip ≤ i) :
    tiltSumBetween d.cG d.pd d.j k ip ≤ tiltSumBetween d.cG d.pd d.j k i := by
  unfold tiltSumBetween
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hnn : 0 ≤ d.cG.box.vthOldHiA * Readout.tiltS d.pd l.val :=
    mul_nonneg hcb.vthOldHi_nonneg ((BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos l).le
  by_cases h1 : k < l ∧ l ≤ ip
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans hip⟩]
  · rw [ite_eq_right h1]
    split_ifs
    · exact hnn
    · exact le_rfl

/-- For adjacent layers `ip = i - 1` with positive charts, nonnegative ramps and vorticities below
`i` and angles `0 ≤ θ_{k,ip} ≤ θ_{k,i} ≤ π/2`, the strain sum `Σ_i` is at least `Σ_ip`. -/
private theorem v9t_SigmaIdx_sub_nonneg {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (ip i : Fin m) (hip : ip.val + 1 = i.val)
    (hchart : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k)
    (hΩ : ∀ k : Fin m, k < i → 0 ≤ x.Omega k)
    (hθ0 : ∀ k : Fin m, k < i → 0 ≤ OldStrainState.thetaIdx P x k ip)
    (hθle : ∀ k : Fin m, k < i → OldStrainState.thetaIdx P x k ip ≤ OldStrainState.thetaIdx P x k i)
    (hθpi : ∀ k : Fin m, k < i → OldStrainState.thetaIdx P x k i ≤ Real.pi / 2) :
    0 ≤ Readings.SigmaIdx eta P t x i - Readings.SigmaIdx eta P t x ip := by
  have hipi : ip < i := by rw [Fin.lt_def]; omega
  unfold Readings.SigmaIdx
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hki : k < i
  · have hk1 : 0 < Readings.zeta P x k 1 := hchart k hki.le
    have hi1 : 0 < Readings.zeta P x i 1 := hchart i le_rfl
    have hp1 : 0 < Readings.zeta P x ip 1 := hchart ip hipi.le
    rw [ite_eq_left hki, OldStrainState.inner_perp_ehat_ehat P x k i hk1 hi1, neg_sq]
    by_cases hkp : k < ip
    · rw [ite_eq_left hkp, OldStrainState.inner_perp_ehat_ehat P x k ip hk1 hp1, neg_sq, ← mul_sub]
      have hsin_p : 0 ≤ Real.sin (OldStrainState.thetaIdx P x k ip) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hθ0 k hki)
          (((hθle k hki).trans (hθpi k hki)).trans (by linarith [Real.pi_pos]))
      have hle : Real.sin (OldStrainState.thetaIdx P x k ip) ≤
          Real.sin (OldStrainState.thetaIdx P x k i) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ0 k hki, Real.pi_pos])
          (hθpi k hki) (hθle k hki)
      have hsq : Real.sin (OldStrainState.thetaIdx P x k ip) ^ 2 ≤
          Real.sin (OldStrainState.thetaIdx P x k i) ^ 2 :=
        pow_le_pow_left₀ hsin_p hle 2
      exact mul_nonneg (mul_nonneg (hw k hki) (hΩ k hki)) (by linarith)
    · rw [ite_eq_right hkp, sub_zero]
      exact mul_nonneg (mul_nonneg (hw k hki) (hΩ k hki)) (sq_nonneg _)
  · have hkp : ¬ k < ip := fun h ↦ hki (h.trans hipi)
    rw [ite_eq_right hki, ite_eq_right hkp, sub_zero]

/-- Along a generic growth run the relative tilt of every layer below the top is at most its value
at planting. -/
theorem v9t_relTilt_upper_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    relTilt (Readout.stageSetup d.pd d.j).P (x t) i ≤
      relTilt (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hi1 : i.val + 1 ≤ d.j := by
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega
  obtain ⟨ip, hip⟩ : ∃ ip : Fin (d.j + 1), ip.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
  have hiple : ip ≤ prevIdx d.j := by omega
  have hipi' : ip ≤ i := Fin.le_def.2 (by omega)
  have hz2 : ∀ k : Fin (d.j + 1), k ≤ prevIdx d.j → ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1 :=
    fun k hk ↦ zeta2_pos_of d hst hcb hrun k hk
  have hfc : ContinuousOn (fun s ↦ relTilt (Readout.stageSetup d.pd d.j).P (x s) i)
      (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    ((continuousOn_relTilt (Readout.stageSetup d.pd d.j).P hst.thNonneg i).comp hx.cont
      (fun s hs ↦ hx.mem s hs)).mono (Icc_subset_Icc le_rfl ht.2)
  have hder : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      HasDerivAt (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i)
        (Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip -
          Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i) s ∧
      Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip -
          Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i ≤ 0 := by
    intro s hs
    have hsO : s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hsO.2.le⟩
    by_cases h0 : i.val = 0
    · have hipeq : ip = i := Fin.ext (by omega)
      have hSig0 : Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i = 0 := by
        unfold Readings.SigmaIdx
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right (by rw [Fin.lt_def]; omega)]
      rw [hipeq, sub_self]
      refine ⟨?_, le_rfl⟩
      have hf : (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i) =
          fun τ ↦ tiltChart (Readout.stageSetup d.pd d.j).P (x τ) i + (x τ).psi :=
        funext fun τ ↦ InitGrowth.relTilt_of_eq_zero _ _ h0
      rw [hf]
      have h := (Along.hasDerivAt_tilt hx hsO i (hz2 i hi s hsI)).add (Along.hasDerivAt_psi hx hsO)
      refine h.congr_deriv ?_
      rw [hSig0]
      ring
    · have hipi : ip.val + 1 = i.val := by omega
      refine ⟨?_, ?_⟩
      · have hf : (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i) =
            fun τ ↦ tiltChart (Readout.stageSetup d.pd d.j).P (x τ) i -
              tiltChart (Readout.stageSetup d.pd d.j).P (x τ) ip :=
          funext fun τ ↦ InitGrowth.relTilt_of_ne_zero _ _ (j := ip) h0 hip
        rw [hf]
        exact Along.hasDerivAt_tilt_sub hx hsO ip i (hz2 ip hiple s hsI) (hz2 i hi s hsI)
      · have hassS0 := hass s hsI
        have hassS := hass s hsI
        rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS
        obtain ⟨hprev, -, -, -, -, -, -, -, -, hold, _⟩ := hassS
        have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
        have hnn : 0 ≤ Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i -
            Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip := by
          refine v9t_SigmaIdx_sub_nonneg d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s
              (x s) ip i hipi
            (fun k hk ↦ hz2 k (hk.trans hi) s hsI) (fun k _ ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
            (fun k _ ↦ ?_) (fun k hk ↦ ?_)
          · unfold Readings.ramp
            exact (RecoverGParentCore.eta_mem_unit hst.hP
              ((Readout.stageSetup d.pd d.j).P.Gam k *
                (s - (Readout.stageSetup d.pd d.j).P.tin k))).1
          · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hk; omega
            have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
            exact le_trans (mul_nonneg hst.hcG.b1_OmOldLoA_nonneg hkσ.le) (hold k hk2).1.1
          · exact (RecoverGParent.thetaIdx_window_of d hst hcb hassS0 k ip (Fin.le_def.2 (by
              omega)) hiple).1
          · have hadd := OldStrainState.thetaIdx_add (Readout.stageSetup d.pd d.j).P (x s) k ip i
            have hθ : 0 ≤ OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) ip i :=
              (RecoverGParent.thetaIdx_window_of d hst hcb hassS0 ip i hipi' hi).1
            linarith
          · have hb := (RecoverGParent.thetaIdx_window_of d hst hcb hassS0 k i hk.le hi).2
            have hm := v9t_tiltSumBetween_mono d hst hcb k i (prevIdx d.j) hi
            have ho : tiltSumBetween d.cG d.pd d.j k (prevIdx d.j) =
                oldTiltSum d.cG d.pd d.j k := rfl
            have hlt := hcb.tilt_lt k (hk.le.trans hi)
            have hab := (abs_le.1 hb).2
            linarith
        linarith
  have hat : (Readout.stageSetup d.pd d.j).tin ∈ Icc (Readout.stageSetup d.pd d.j).tin t :=
    ⟨le_rfl, ht.1⟩
  have hmono := ODE.sub_le_mul_of_deriv_le hfc (fun s hs ↦ (hder s hs).1) (fun s hs ↦ (hder s hs).2)
    hat ⟨ht.1, le_rfl⟩ ht.1
  rw [zero_mul, hx0] at hmono
  linarith

/-- At planting the relative tilt of the base layer is `s_*`, and for a layer `i ≥ 1` it equals the
readout's relative tilt `ϑ_{i+1}` at the start time `tIn (j + 1)`. -/
theorem v9t_relTilt_x0 (d : LeafData) (hst : GenStanding d) :
    (∀ i : Fin (d.j + 1), i.val = 0 →
        relTilt (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i = d.P.sStar) ∧
      ∀ i : Fin (d.j + 1), i.val ≠ 0 →
        d.S.vartheta (i.val + 1) (d.S.tIn (d.j + 1)) =
          relTilt (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i := by
  have hidx0 := idx_at_tIn d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨n, rfl⟩ : ∃ n, jj = n + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  have hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2) := hst.hH
  have hidx : Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1 := hidx0
  dsimp only [LeafData.pd, LeafData.S] at *
  have hx0 := InitGeneric.traj_tIn_eq_x0 (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hP := InitGeneric.stageOut_P_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have htIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hphi : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).phi (i.val + 1)
      ((Protocol.readout W P N1 k).tIn (n + 2)) =
        tiltChart (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i
    rw [htIn, Bridge.readout_phi_eq W P N1 k hidx i, hx0, hP]
    rfl
  have hpsi : (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi := by
    have hle : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
        Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
      rw [Bridge.protocolData_tin, ← htIn, ← hH.tIn_one]
      exact InitGeneric.tIn_one_le hH (n + 2) (by omega) le_rfl
    rw [htIn, Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := InitGrowth.vartheta_one_at_tIn hH
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt at h
    rw [ite_eq_right one_ne_zero, Nat.sub_self, ite_eq_left rfl] at h
    have hp := hphi i
    simp only [hi, zero_add] at hp
    rw [hp, hpsi, sub_neg_eq_add] at h
    rw [InitGrowth.relTilt_of_eq_zero _ _ hi]
    exact h
  · have e : i.val + 1 - 1 = (⟨i.val - 1, by omega⟩ : Fin (n + 2)).val + 1 := by simp; omega
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt
    rw [e, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _), hphi i,
        hphi ⟨i.val - 1, by omega⟩,
      InitGrowth.relTilt_of_ne_zero _ _ (j := ⟨i.val - 1, by omega⟩) hi rfl]

end GrowthOlderLayersUpperStatement
end AffineCore.Leaves
end
