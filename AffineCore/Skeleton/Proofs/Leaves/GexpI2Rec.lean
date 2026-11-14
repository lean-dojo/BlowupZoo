/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Leaves.GExpansionRec
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The growth expansion, item I2

We prove `GexpI2Rec`: along a generic growth run in `GExpansion.Along`, the effective gradient
`calG` felt by the top layer differs from its leading term `Aamp_prev sin ϑ` by at most
`K_og εs σ^2 s`, so the layers older than the previous one contribute only a small fraction. The
proof bounds the old contributions by the scheduled gradient scales and absorbs them.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace GexpI2Rec

open AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.GExpansion BoxesGrowth Protocol
  Protocol.StageSetup Protocol.StageSetup.Boxes Leaves GrowthRates GrowthReadings RecoverGTop
  RecoverGParent OldStrainState

/-- A sum over the layers below the top splits into the previous layer plus the layers below it. -/
private theorem sum_split {j : ℕ} (hj : 1 ≤ j) (f : Fin (j + 1) → ℝ) :
    (∑ k : Fin (j + 1), if k < Fin.last j then f k else 0)
      = f ⟨j - 1, by omega⟩ + ∑ k : Fin (j + 1), if k.val < j - 1 then f k else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j - 1, by omega⟩ : Fin (j + 1))),
    ite_eq_left (Fin.lt_def.2 (by simp; omega))]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j - 1, by omega⟩ : Fin (j + 1))),
    ite_eq_right (by simp), zero_add]
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have hne : k ≠ ⟨j - 1, by omega⟩ := (Finset.mem_erase.1 hk).1
  have hkv : k.val ≠ j - 1 := fun h ↦ hne (Fin.ext h)
  by_cases h1 : k.val < j - 1
  · rw [ite_eq_left (Fin.lt_def.2 (by simp; omega)), ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ ?_)]
    have := Fin.lt_def.1 h; simp at this; omega

/-- Along a generic growth run, the old part of `calG`, the effective gradient minus the previous
layer's term `Aamp_prev sin ϑ`, is at most
`|A₀| + (1 + 2 kAmpHold εs) (5/2 C_ϑ ∑ σ_{p+1}^2 s_{p+2} + s ∑ σ_{p+1}^2)`, with sums over the older
layers `p < j - 1`. -/
private theorem old_le_sums (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hA : Along d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      |GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) -
          Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t)
              ⟨d.j - 1, by have := hst.one_le; omega⟩ *
            Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))| ≤
        |d.P.A0| + (1 + 2 * (d.L.kAmpHold * d.epsS)) *
          (5 / 2 * d.W.Cvth *
              (∑ p ∈ Finset.range (d.j - 1), (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2 *
                tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 2)) +
            sAngG d *
              ∑ p ∈ Finset.range (d.j - 1),
                (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2) := by
  have hj := hst.one_le
  have hv : GrowthValues d := growthValues_ofLetters d hst.hcGeq
  have hcb : ChartBudget d :=
    chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hst.hCdef
  have hb : VthTopSigns d := vthTopSigns_ofLetters d hst hv.vthTopLoA hv.vthTopHiR hv.vthTopLoR
    hv.OmOldLoA hv.phiTopR1 hv.phiTopR2 hv.vthTopHiA hv.vthOldHiA hst.hCdef
  obtain ⟨-, -, hass, hF⟩ := hA
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσdef
  set s := tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
  set Pl := (Readout.stageSetup d.pd d.j).P
  have hsigEq : ∀ kk : Fin (d.j + 1),
      (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1) := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσdef, Bridge.readout_sigma_succ]; rfl
  intro t ht
  have hramp : Readings.ramp d.pd.pr.eta Pl t ⟨d.j - 1, by omega⟩ = 1 :=
    growth_ramp_prev_one d hst ht.1
  have hang : Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
      Real.arcsin (Readings.ehat Pl (x t) ⟨d.j - 1, by omega⟩ 0) =
        relTilt Pl (x t) (Fin.last d.j) := by
    rw [relTilt_eq_thetaIdx Pl (x t) (Fin.last d.j) (by simp; omega)]
    change _ = tiltChart Pl (x t) (Fin.last d.j) - tiltChart Pl (x t) ⟨(Fin.last d.j).val - 1, _⟩
    have hidx : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx]; rfl
  have hsplit := sum_split hj (fun k ↦ Readings.ramp d.pd.pr.eta Pl t k *
    Readings.Aamp Pl (x t) k *
      Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat Pl (x t) k 0)))
  have hOldS : GrowthReadings.calGState d.pd.pr.eta Pl t (x t) (Fin.last d.j) -
      Readings.Aamp Pl (x t) ⟨d.j - 1, by omega⟩ * Real.sin (relTilt Pl (x t) (Fin.last d.j))
        = Pl.A0 * Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) + (x t).psi) +
          ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then Readings.ramp d.pd.pr.eta Pl t k *
            Readings.Aamp Pl (x t) k *
              Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
                Real.arcsin (Readings.ehat Pl (x t) k 0)) else 0 := by
    unfold GrowthReadings.calGState
    rw [hsplit, hramp, hang, one_mul]
    ring
  rw [hOldS]
  have hterm : ∀ k : Fin (d.j + 1), k.val < d.j - 1 →
      0 ≤ Readings.ramp d.pd.pr.eta Pl t k * Readings.Aamp Pl (x t) k *
          Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat Pl (x t) k 0)) ∧
        Readings.ramp d.pd.pr.eta Pl t k * Readings.Aamp Pl (x t) k *
          Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat Pl (x t) k 0)) ≤
          (1 + 2 * (d.L.kAmpHold * d.epsS)) * σ (k.val + 1) ^ 2 *
            (5 / 2 * d.W.Cvth * s (k.val + 2) + sAngG d) := by
    intro k hk
    have hklt : k < Fin.last d.j := Fin.lt_def.2 (by simp; omega)
    have hw : 0 ≤ Readings.ramp d.pd.pr.eta Pl t k ∧ Readings.ramp d.pd.pr.eta Pl t k ≤ 1 := by
      unfold Readings.ramp; exact RecoverGParentCore.eta_mem_unit hst.hP _
    have hAk : 0 ≤ Readings.Aamp Pl (x t) k ∧
        Readings.Aamp Pl (x t) k ≤ (1 + 2 * (d.L.kAmpHold * d.epsS)) * σ (k.val + 1) ^ 2 := by
      have h := (hF t ht).aOld k.val hk
      have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
      have h' : 1 - d.cG.box.aOldA ≤ ampRatio Pl (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
            (layerIdx d.j k.val) ∧
          ampRatio Pl (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) (layerIdx d.j k.val) ≤
            1 + d.cG.box.aOldA := h
      rw [hidx] at h'
      unfold ampRatio at h'
      rw [hsigEq, hv.aOldA] at h'
      obtain ⟨hS1, -⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
      dsimp only [LeafData.S] at hS1
      have hσk : 0 < σ (k.val + 1) := lt_of_lt_of_le zero_lt_one (hS1.2.1 (k.val + 1) (by omega))
      have hσ2 : 0 < σ (k.val + 1) ^ 2 := by positivity
      rw [le_div_iff₀ hσ2] at h'
      rw [div_le_iff₀ hσ2] at h'
      have hTol1 : 2 * (d.L.kAmpHold * d.epsS) ≤ 1 := by
        have h1 := hst.hsmall.ampHold_eps
        have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
        linarith only [h1, hε4]
      exact ⟨le_trans (mul_nonneg (by linarith) hσ2.le) h'.1, h'.2⟩
    obtain ⟨hθ0, hθ1⟩ := thetaIdx_top_window_of d hst hcb hb (hass t ht) k hklt
    have hθeq : Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat Pl (x t) k 0) = thetaIdx Pl (x t) k (Fin.last d.j) := rfl
    have hθle : thetaIdx Pl (x t) k (Fin.last d.j) ≤ oldTiltSum d.cG d.pd d.j k + sAngG d := by
      have hadd := thetaIdx_add Pl (x t) k ⟨d.j - 1, by omega⟩ (Fin.last d.j)
      have hprev := thetaIdx_prev_window_of d hst hcb (hass t ht) k
        (by change k.val ≤ d.j - 1; omega)
      have hrel : thetaIdx Pl (x t) ⟨d.j - 1, by omega⟩ (Fin.last d.j) =
          relTilt Pl (x t) (Fin.last d.j) := by cas
      have hvth : relTilt Pl (x t) (Fin.last d.j) ≤ sAngG d := by
        have h := (hF t ht).vth
        have h' : relTilt Pl (x t) (Fin.last d.j) ≤
            d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := h.2
        rw [hv.vthTopHiR, sAngG_eq, one_mul] at h'
        exact h'
      have habs := (abs_le.1 hprev.2).2
      rw [← hadd, hrel]
      have : thetaIdx Pl (x t) k (prevIdx d.j) = thetaIdx Pl (x t) k ⟨d.j - 1, by omega⟩ := rfl
      linarith
    have hOldS := oldTiltSum_le_lin d hst hv k hk
    have hsin0 : 0 ≤ Real.sin (thetaIdx Pl (x t) k (Fin.last d.j)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (hθ1.trans (by linarith [Real.pi_pos]))
    have hsinle : Real.sin (thetaIdx Pl (x t) k (Fin.last d.j)) ≤
        5 / 2 * d.W.Cvth * s (k.val + 2) + sAngG d :=
      (Real.sin_le hθ0).trans (hθle.trans (by linarith [hOldS.2]))
    rw [hθeq]
    refine ⟨mul_nonneg (mul_nonneg hw.1 hAk.1) hsin0, ?_⟩
    have h1 : Readings.ramp d.pd.pr.eta Pl t k * Readings.Aamp Pl (x t) k ≤
        (1 + 2 * (d.L.kAmpHold * d.epsS)) * σ (k.val + 1) ^ 2 :=
      le_trans (mul_le_of_le_one_left hAk.1 hw.2) hAk.2
    have h1' : 0 ≤ Readings.ramp d.pd.pr.eta Pl t k * Readings.Aamp Pl (x t) k :=
      mul_nonneg hw.1 hAk.1
    exact mul_le_mul h1 hsinle hsin0 (le_trans h1' h1)
  have hsum : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then Readings.ramp d.pd.pr.eta Pl t k *
        Readings.Aamp Pl (x t) k *
          Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat Pl (x t) k 0)) else 0) ≤
      ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
          (1 + 2 * (d.L.kAmpHold * d.epsS)) * σ (k.val + 1) ^ 2 *
            (5 / 2 * d.W.Cvth * s (k.val + 2) + sAngG d) else 0 :=
    Finset.sum_le_sum fun k _ ↦ by grind
  have hsum0 : 0 ≤ ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then Readings.ramp d.pd.pr.eta Pl t k *
        Readings.Aamp Pl (x t) k *
          Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) -
            Real.arcsin (Readings.ehat Pl (x t) k 0)) else 0 :=
    Finset.sum_nonneg fun k _ ↦ by grind
  have hreidx : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
          (1 + 2 * (d.L.kAmpHold * d.epsS)) * σ (k.val + 1) ^ 2 *
            (5 / 2 * d.W.Cvth * s (k.val + 2) + sAngG d) else 0)
      = (1 + 2 * (d.L.kAmpHold * d.epsS)) *
          (5 / 2 * d.W.Cvth * (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2 * s (p + 2)) +
            sAngG d * ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_fin_eq_sum_range]
    rw [← Finset.sum_subset (Finset.range_mono (show d.j - 1 ≤ d.j + 1 by omega))]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_range.1 hp
      rw [dite_eq_left (by omega), ite_eq_left hp']
      ring
    · intro p hp hpn
      have hp1 := Finset.mem_range.1 hp
      have hp2 : ¬ p < d.j - 1 := fun h ↦ hpn (Finset.mem_range.2 h)
      rw [dite_eq_left hp1, ite_eq_right hp2]
  have hA0eq : Pl.A0 = d.P.A0 := by
    change (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0
    exact Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hbase :
      |Pl.A0 * Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) + (x t).psi)| ≤
        |d.P.A0| := by
    rw [abs_mul, hA0eq]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  calc |Pl.A0 * Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) + (x t).psi) + _|
      ≤ |Pl.A0 * Real.sin (Real.arcsin (Readings.ehat Pl (x t) (Fin.last d.j) 0) + (x t).psi)| +
          |_| :=
        abs_add_le _ _
    _ ≤ |d.P.A0| + _ := by
        rw [abs_of_nonneg hsum0]
        exact add_le_add hbase (hsum.trans hreidx.le)

/-- Reindexing `∑_{i ∈ [1, n]} f i = ∑_{p < n} f (p + 1)`. -/
private theorem sum_Icc_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ p ∈ Finset.range n, f (p + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- From the schedule, with `σ = sigJ d` and `s = sAngG d`: `∑ σ_{p+1}^2 s_{p+2} ≤ (4/3) εs^2 σ^2 s`
and `∑ σ_{p+1}^2 ≤ (16/15) εs^2 σ^2` over the layers `p < j - 1`, and `|A₀| ≤ εs σ^2 s`. -/
private theorem sched (d : LeafData) (hst : GenStanding d) :
    (∑ p ∈ Finset.range (d.j - 1),
        (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2 *
          tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 2)) ≤
      4 / 3 * d.epsS ^ 2 * (sigJ d ^ 2 * sAngG d) ∧
    (∑ p ∈ Finset.range (d.j - 1), (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2) ≤
      16 / 15 * d.epsS ^ 2 * sigJ d ^ 2 ∧
    |d.P.A0| ≤ d.epsS * (sigJ d ^ 2 * sAngG d) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, _, _, _, _, _, _, _, _, _, _, hS14, _⟩ :=
    hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3 hS14
  obtain ⟨hsAng, _, hεs4⟩ := sAngG_window d hst
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma
  set s := tiltAlong d.P d.N1 d.k σ
  have hσ1 : ∀ q : ℕ, q ≤ d.j → 1 ≤ σ q := fun q hq ↦ hS1.2.1 q (by omega)
  have hsep : σ (d.j - 1) ≤ d.epsS * σ d.j := (hS1.1 d.j hj le_rfl).2
  have hσj : 1 ≤ σ d.j := hσ1 d.j le_rfl
  have hσjm : 1 ≤ σ (d.j - 1) := hσ1 (d.j - 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
    · have h0 : d.j - 1 = 0 := by omega
      rw [h0, Finset.sum_range_zero]
      have : 0 ≤ sigJ d ^ 2 * sAngG d := mul_nonneg (sq_nonneg _) hsAng.le
      positivity
    · have hgeo := hS14.2.2.1 (d.j - 1) (by omega) (by omega)
      rw [sum_Icc_one] at hgeo
      have hre : (∑ p ∈ Finset.range (d.j - 1), s (p + 1 + 1) * σ (p + 1) ^ 2) =
          ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2 * s (p + 2) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm]
      rw [hre, show d.j - 1 + 1 = d.j from by omega] at hgeo
      have hsj : 0 < s d.j := (hS3.1 d.j hj2 (Nat.le_succ _)).1
      have hstep : σ (d.j - 1) * s d.j ≤ d.epsS * (σ d.j * s (d.j + 1)) :=
        hS14.2.1 d.j hj2 le_rfl
      have htop : s d.j * σ (d.j - 1) ^ 2 ≤ d.epsS ^ 2 * (σ d.j ^ 2 * s (d.j + 1)) := by
        have h1 : s d.j * σ (d.j - 1) ^ 2 = σ (d.j - 1) * (σ (d.j - 1) * s d.j) := by ring
        rw [h1]
        calc σ (d.j - 1) * (σ (d.j - 1) * s d.j)
            ≤ (d.epsS * σ d.j) * (d.epsS * (σ d.j * s (d.j + 1))) :=
              mul_le_mul hsep hstep (mul_nonneg (by linarith) hsj.le) (by nlinarith)
          _ = d.epsS ^ 2 * (σ d.j ^ 2 * s (d.j + 1)) := by ring
      have hR : 0 ≤ d.epsS ^ 2 * (σ d.j ^ 2 * s (d.j + 1)) := by
        have : 0 < s (d.j + 1) := hsAng
        positivity
      change (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2 * s (p + 2)) ≤
        4 / 3 * d.epsS ^ 2 * (σ d.j ^ 2 * s (d.j + 1))
      nlinarith
  · have h := oldSqSum_le d hst
    have hsq : σ (d.j - 1) ^ 2 ≤ d.epsS ^ 2 * σ d.j ^ 2 := by nlinarith
    change (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2) ≤ 16 / 15 * d.epsS ^ 2 * σ d.j ^ 2
    nlinarith
  · have hA0 : 0 ≤ d.P.A0 := le_trans zero_le_one hst.hP.one_le_A0
    rw [abs_of_nonneg hA0]
    have h := hS14.2.2.2.1 (d.j + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h
    exact h

/-- The arithmetic of item I2: an old part bounded by the base and two scheduled sums, each small
against `X`, is at most `(1 + 8 C_v) εs X`. -/
private theorem absorb {εs k Cv X old A0 S1 S2 : ℝ} (hεs : 0 ≤ εs) (hεs4 : εs ≤ 1 / 4)
    (hk : 0 ≤ k) (hk2 : 2 * k * εs ≤ 1) (hCv : 1 ≤ Cv) (hX : 0 ≤ X)
    (hOldS : |old| ≤ A0 + (1 + 2 * k * εs) * (5 / 2 * Cv * S1 + S2)) (hA0 : A0 ≤ εs * X)
    (hS1 : S1 ≤ 4 / 3 * εs ^ 2 * X) (hS2 : S2 ≤ 16 / 15 * εs ^ 2 * X) :
    |old| ≤ (1 + 8 * Cv) * εs * X := by
  have hkε : 0 ≤ 2 * k * εs := by positivity
  have h1 : 5 / 2 * Cv * S1 + S2 ≤ (10 / 3 * Cv + 16 / 15) * εs ^ 2 * X := by nlinarith
  have h2 : (1 + 2 * k * εs) * (5 / 2 * Cv * S1 + S2) ≤
      2 * ((10 / 3 * Cv + 16 / 15) * εs ^ 2 * X) := by
    have hnn : 0 ≤ (10 / 3 * Cv + 16 / 15) * εs ^ 2 * X := by positivity
    nlinarith
  have h3 : 2 * ((10 / 3 * Cv + 16 / 15) * εs ^ 2 * X) ≤ 8 * Cv * εs * X := by
    have h4 : 2 * (10 / 3 * Cv + 16 / 15) * εs ≤ 8 * Cv := by nlinarith
    have hεX : 0 ≤ εs * X := mul_nonneg hεs hX
    have := mul_le_mul_of_nonneg_right h4 hεX
    nlinarith
  nlinarith

/-- Item I2 with the constant `K_og`: along a generic growth run, `|calG - Aamp_prev sin ϑ|` is at
most `K_og εs σ^2 s`. -/
private theorem oldG_abs_le (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hA : Along d c x) : I2 d c x (K_og d.W) := by
  intro t ht
  change _ ≤ (1 + 8 * d.W.Cvth) * d.epsS * (sigJ d ^ 2 * sAngG d)
  have hOldS := old_le_sums d hst hA t ht
  obtain ⟨hS1, hS2, hA0⟩ := sched d hst
  obtain ⟨hsA0, _, hεs4⟩ := sAngG_window d hst
  have hεs := hst.hεs
  have hk : 0 ≤ d.L.kAmpHold := hst.hL.kAmpHold_pos.le
  have hk2 : 2 * d.L.kAmpHold * d.epsS ≤ 1 := by
    have h1 := hst.hsmall.ampHold_eps
    have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [h1, hε4]
  have hCv : 1 ≤ d.W.Cvth := hst.hW.Cvth_gt.le
  have hX : 0 ≤ sigJ d ^ 2 * sAngG d := mul_nonneg (sq_nonneg _) hsA0.le
  have hS2' : sAngG d *
        ∑ p ∈ Finset.range (d.j - 1), (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) ^ 2
      ≤ 16 / 15 * d.epsS ^ 2 * (sigJ d ^ 2 * sAngG d) := by nlinarith
  have hOldS' := hOldS
  rw [show (1 + 2 * (d.L.kAmpHold * d.epsS)) = (1 + 2 * d.L.kAmpHold * d.epsS) by ring] at hOldS'
  exact absorb hεs.le hεs4 hk hk2 hCv hX hOldS' hA0 hS1 hS2'

end GexpI2Rec

open Leaves.GexpI2Rec in
/-- Along every generic growth run in `Along`, item I2 holds with the constant `K_og`. -/
theorem GexpI2Rec.proof : GexpI2Rec := fun d _ _ hst hA ↦ oldG_abs_le d hst hA

end AffineCore.Leaves
