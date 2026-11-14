/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState

/-!
# The growth rate and the planted slope window at planting

Under the planting standing `PreStanding d`, `acoef_floor_facts_of_pre` shows that the old mass is
a small multiple of `σ ^ 2 * sin s` and that the floor numerator of the top layer dominates it.
From this the stage rate `Γ` is at most `taMaxCoef` times the growth rate floor
`HitsFromBoxes.acoefLoPoint rLoR u*₀` (`rate_of_letters`), the planted slope has the upper bound
`ustar0_le_of_pre`, and `u*₀` lies within `1 ± δ/4` of `N / σ` (`us0_window_of_letters`).
`PreStanding` and the other facts about the planted state are in
`AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState`.
-/

public section

noncomputable section
open Set
namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthPlanting
open Protocol Leaves BoxesGrowth GrowthAdequate

/-- At planting the old mass is a small multiple of `σ ^ 2 * sin s`, the floor numerator of the
top layer dominates the matching multiple, and that numerator over `N` bounds the top acoef. -/
theorem acoef_floor_facts_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) :
    |(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) ∧
    ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) ≤
      (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) ∧
    ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
        (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≤
      Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hv0 := hst.hcG.vthTopLoR_nonneg
  have hv1 := hst.hcG.b1_vthTopLoR_le_one
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsπ : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hjordan : (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have := Real.mul_le_sin hs0.le hsπ
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith
  have hA := massA_le hst haOld
  rw [← hsA] at hA
  have hcoef0 : 0 ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) :=
    mul_nonneg hεs.le (by linarith only [haOld])
  have hAη : |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    refine le_trans hA ?_
    have h3 := mul_le_mul_of_nonneg_left hjordan (mul_nonneg hcoef0 (sq_nonneg (d.S.sigma d.j)))
    have e : Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]
    have e2 : d.epsS * (3 + 2 * d.cG.box.aOldR) *
        (d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle) =
        d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Readout.stageSetup d.pd d.j).inp.sAngle := by ring
    rw [e2]; exact h3
  have h1p : 0 ≤ 1 - d.cG.box.aPrevR := by linarith
  have hsinv : Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle -
      (1 - d.cG.box.vthTopLoR) * (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    have h := Real.abs_sin_sub_sin_le (Readout.stageSetup d.pd d.j).inp.sAngle
      (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle)
    have h' : |(Readout.stageSetup d.pd d.j).inp.sAngle -
        d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle| =
        (1 - d.cG.box.vthTopLoR) * (Readout.stageSetup d.pd d.j).inp.sAngle := by
      rw [abs_of_nonneg (by nlinarith)]; ring
    rw [h'] at h
    have h2 := (abs_le.1 h).2
    linarith only [h2]
  have hnum : ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) ≤
      (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) := by
    have hlow : (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - (1 - d.cG.box.vthTopLoR) *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) ≤
        (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1p (sq_nonneg _))
      have : (1 - d.cG.box.vthTopLoR) * (Readout.stageSetup d.pd d.j).inp.sAngle ≤
          (1 - d.cG.box.vthTopLoR) *
            (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
        mul_le_mul_of_nonneg_left hjordan (by linarith only [hv1])
      linarith only [this, hsinv]
    have e : ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - (1 - d.cG.box.vthTopLoR) *
            (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]
    linarith only [hlow, hAη]
  refine ⟨hAη, hnum, ?_⟩
  have hH := hst.hH
  have hidx' := hidx
  unfold HitsFromBoxes.oldMass
  simp_rw [frozen_sig_eq]
  rw [hn] at hH hidx' ⊢
  have hang0 : 0 ≤ (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn]; exact hs0.le
  have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle ≤ Real.pi / 2 := by grind
  have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
    intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
  have ha := acoef_top_x0_ge d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hH hidx' hTol hz2.le
    hv0 hv1 hang0 hang1 hOld'
  unfold LeafData.pd at ha ⊢
  have e1 : (∑ x : Fin (n + 1 + 1), (if x.val + 2 ≤ n + 1 then
      (1 + d.cG.box.aOldR) * d.S.sigma (x.val + 1) ^ 2 else 0)) =
      ∑ i : Fin (n + 2), (if i.val + 2 ≤ n + 1 then
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma (i.val + 1) ^ 2
        else 0) := rfl
  have e2 : d.S.sigma (n + 1) = (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) := rfl
  rw [e1, e2]
  refine le_trans (le_of_eq ?_) ha
  congr 1
  ring

/-- Under the planting standing the stage rate `Γ` is at most `taMaxCoef` times the growth rate
floor `HitsFromBoxes.acoefLoPoint rLoR u*₀`. -/
theorem rate_of_letters {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) (hchi : 0 < d.cG.box.chiHiR)
    (hr0 : 0 ≤ d.cG.box.rLoR) (hτ0 : 0 ≤ d.cG.cap.taMaxCoef)
    (hlet : d.cG.box.chiHiR * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ^ 2 ≤
      d.cG.cap.taMaxCoef * d.cG.box.rLoR *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) :
    (Readout.inputs d.pd d.j).Gam ≤
      d.cG.cap.taMaxCoef * (HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rLoR * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
        (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hsig : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = d.S.sigma d.j := by
    rw [frozen_sig_eq]; congr 1; simp [prevIdx]; omega
  have hsl : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rfl
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsin0 : 0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hΓ : (Readout.inputs d.pd d.j).Gam =
      d.S.sigma d.j * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hsA]
    have e : (Readout.inputs d.pd d.j).Gam =
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
    rw [e]; rfl
  obtain ⟨hAη, hnum, hfloorN⟩ := acoef_floor_facts_of_pre hst hidx hTol hz2 hOld haOld hp1
  have hA0' : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    refine add_nonneg (abs_nonneg _) ?_
    unfold HitsFromBoxes.oldMass
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hcoef0 : 0 ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) :=
    mul_nonneg hεs.le (by linarith only [haOld])
  have hη0 : 0 ≤ Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) := by
    have := Real.pi_pos; positivity
  have hXpos : 0 < d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    mul_pos (pow_pos hσ 2) hsin0
  have hc₁ : 0 < (1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) := by
    rcases le_or_gt ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) 0 with hc | hc
    · have : d.cG.cap.taMaxCoef * d.cG.box.rLoR * _ ≤
          0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ0 hr0) hc
      have h2 : 0 < d.cG.box.chiHiR * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ^
          2 := by positivity
      exfalso; linarith only [this, h2, hlet]
    · exact hc
  have hnum0 : 0 < (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
      Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) :=
    lt_of_lt_of_le (mul_pos hc₁ hXpos) hnum
  have hu := ustar0_ge_of_pre hst hidx hz2 hOld (div_pos hnum0 hNpos) hfloorN
  have haBox : HitsFromBoxes.acoefLoPoint d.cG.box (Readout.stageSetup d.pd d.j).P
      (Frozen.ofStage d.cG.cap d.pd d.j) =
      ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
        ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiHiR) := by
    unfold HitsFromBoxes.acoefLoPoint; rw [hsig, hsl]; ring
  rw [hΓ, haBox]
  have hu' := hu
  rw [show d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
      |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) =
      d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
        (|(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) by ring] at hu'
  exact rate_real hσ hsin0 hNpos hchi hr0 hτ0 hnum0 hA0' hAη hη0 hlet hnum hu'

/-- Under the planting standing, `u*₀ ≤ sqrt (N sin s / aLo)` for a floor `aLo` of `acoef`. -/
theorem ustar0_le_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) {aLo : ℝ} (haLo : 0 < aLo)
    (hfl : aLo ≤ Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
      (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j)) :
    (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      Real.sqrt ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / aLo) := by
  have hj1 := hst.one_le
  have hH := hst.hH
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  rw [hn] at hH hidx hfl ⊢
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hb : Readings.bcoef (Readout.stageSetup d.pd (n + 1)).P (Readout.stageSetup d.pd (n + 1)).x0
      (Fin.last (n + 1)) =
      (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) *
        Real.sin (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by
    unfold Readings.bcoef LeafData.pd
    rw [hPF.top_zeta, (Mat2.unitAt_coord _).1]
  have hNpos : 0 < (Readout.stageSetup d.pd (n + 1)).P.Nlay (Fin.last (n + 1)) := by
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hsA : (Readout.stageSetup d.pd (n + 1)).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    rw [← hn]
    change (Readout.inputs d.pd d.j).sAngle =
        (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hsin : 0 ≤ Real.sin (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by
    rw [hsA]
    refine Real.sin_nonneg_of_nonneg_of_le_pi hst.sched.sTilt_pos.le ?_
    have := (sTilt_le_epsS hst).1; have := hst.hsmall.epss_le_half; have :=
      Real.pi_gt_three; linarith
  change Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd (n + 1)).P
      (Readout.stageSetup d.pd (n + 1)).tin
    (Readout.stageSetup d.pd (n + 1)).x0 (Fin.last (n + 1)) ≤ _
  unfold Readings.ustar
  rw [Protocol.stageSetup_tin, hb]
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (mul_nonneg hNpos.le hsin) haLo hfl

/-- Under the planting standing, the planted slope lies within `1 ± δ/4` of `N_{j+1} / σ_{j-1}`. -/
theorem us0_window_of_letters {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : (1 - δ / 4) ^ 2 * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ≤ 1)
    (hhi : 1 ≤ (1 + δ / 4) ^ 2 *
      ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) :
    (1 - δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) ≤
      BoxesGeneric.ustarAt d.pd d.j ∧
      BoxesGeneric.ustarAt d.pd d.j ≤
        (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hv0 := hst.hcG.vthTopLoR_nonneg
  have hv1 := hst.hcG.b1_vthTopLoR_le_one
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
        (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hσeq : Readout.sigma d.pd (d.j - 1) = d.S.sigma d.j := by
    unfold LeafData.pd; rw [← Bridge.readout_sigma_succ]; congr 1; omega
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsπ : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hsin0 : 0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hNeq : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) = N d.P d.N1 (d.j + 1) := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change (Readout.inputs d.pd (n + 1)).Nlay = _
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
  have hNpos : 0 < N d.P d.N1 (d.j + 1) := lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hjordan : (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have := Real.mul_le_sin hs0.le hsπ
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith
  have hA := massA_le hst haOld
  rw [← hsA] at hA
  have hcoef0 : 0 ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) :=
    mul_nonneg hεs.le (by linarith only [haOld])
  have hAη : |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    refine le_trans hA ?_
    have h3 := mul_le_mul_of_nonneg_left hjordan (mul_nonneg hcoef0 (sq_nonneg (d.S.sigma d.j)))
    have e : Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]
    have e2 : d.epsS * (3 + 2 * d.cG.box.aOldR) *
        (d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle) =
        d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Readout.stageSetup d.pd d.j).inp.sAngle := by ring
    rw [e2]; exact h3
  have hA0' : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    refine add_nonneg (abs_nonneg _) ?_
    unfold HitsFromBoxes.oldMass
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have h1p : 0 ≤ 1 - d.cG.box.aPrevR := by linarith
  have hsinv : Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - (1 - d.cG.box.vthTopLoR) *
      (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    have h := Real.abs_sin_sub_sin_le (Readout.stageSetup d.pd d.j).inp.sAngle
        (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle)
    have h' : |(Readout.stageSetup d.pd d.j).inp.sAngle - d.cG.box.vthTopLoR *
        (Readout.stageSetup d.pd d.j).inp.sAngle| =
        (1 - d.cG.box.vthTopLoR) * (Readout.stageSetup d.pd d.j).inp.sAngle := by
      rw [abs_of_nonneg (by nlinarith)]; ring
    rw [h'] at h
    have h2 := (abs_le.1 h).2
    linarith only [h2]
  have hnum : ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * (d.S.sigma d.j ^ 2 *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) ≤
      (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) := by
    have hlow : (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - (1 - d.cG.box.vthTopLoR) *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) ≤
        (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1p (sq_nonneg _))
      have : (1 - d.cG.box.vthTopLoR) * (Readout.stageSetup d.pd d.j).inp.sAngle ≤
          (1 - d.cG.box.vthTopLoR) *
            (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
        mul_le_mul_of_nonneg_left hjordan (by linarith only [hv1])
      linarith only [this, hsinv]
    have e : ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * (d.S.sigma d.j ^ 2 *
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - (1 - d.cG.box.vthTopLoR) *
            (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]
    linarith only [hlow, hAη]
  have hXpos : 0 < d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    mul_pos (pow_pos hσ 2) hsin0
  have hc₁ : 0 < (1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) := by
    have : 0 < (1 + δ / 4) ^ 2 := by positivity
    by_contra hc
    have hc' := le_of_not_gt hc
    have := mul_nonpos_of_nonneg_of_nonpos this.le hc'
    linarith
  have hnum0 : 0 < (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
      Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) :=
    lt_of_lt_of_le (mul_pos hc₁ hXpos) hnum
  have hfloorN :
      ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
        (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≤
      Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) := by
    have hH := hst.hH
    have hidx' := hidx
    unfold HitsFromBoxes.oldMass
    simp_rw [frozen_sig_eq]
    rw [hn] at hH hidx' ⊢
    have hang0 : 0 ≤ (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn]; exact hs0.le
    have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle ≤ Real.pi / 2 := by
      rw [← hn]; exact hsπ
    have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
        (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
          (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
      intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
    have ha := acoef_top_x0_ge d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hH hidx' hTol hz2.le
        hv0 hv1 hang0 hang1 hOld'
    unfold LeafData.pd at ha ⊢
    have e1 : (∑ x : Fin (n + 1 + 1),
        (if x.val + 2 ≤ n + 1 then (1 + d.cG.box.aOldR) * d.S.sigma (x.val + 1) ^ 2 else 0)) =
        ∑ i : Fin (n + 2), (if i.val + 2 ≤
          n +
          1 then
          (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma
           (i.val + 1) ^ 2 else 0) := rfl
    have e2 : d.S.sigma (n + 1) = (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) := rfl
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) ha
    congr 1
    ring
  have hNl : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by rw [hNeq]; exact hNpos
  have haLo := div_pos hnum0 hNl
  have hlow := ustar0_ge_of_pre hst hidx hz2 hOld haLo hfloorN
  have hup := ustar0_le_of_pre hst hidx haLo hfloorN
  have hust : BoxesGeneric.ustarAt d.pd d.j = (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := rfl
  rw [hust, hσeq]
  constructor
  · refine le_trans ?_ hlow
    rw [hNeq]
    have hXA : 0 < d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
        |(Readout.stageSetup d.pd d.j).P.A0| +
            HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by linarith
    apply Real.le_sqrt_of_sq_le
    rw [show N d.P d.N1 (d.j + 1) * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
        ((d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
          |(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) /
            N d.P d.N1 (d.j + 1)) =
        N d.P d.N1 (d.j + 1) ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
          |(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) by field_simp]
    rw [le_div_iff₀ hXA]
    have hXA' : d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
        |(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
        (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
      linarith
    have hsq0 : 0 ≤ ((1 - δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) ^ 2 := sq_nonneg _
    calc ((1 - δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) ^ 2 *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle +
            |(Readout.stageSetup d.pd d.j).P.A0| +
            HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))
        ≤ ((1 - δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) ^ 2 *
          ((1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
            (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) :=
          mul_le_mul_of_nonneg_left hXA' hsq0
      _ = ((1 - δ / 4) ^ 2 * (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) *
          (N d.P d.N1 (d.j + 1) ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by grind
      _ ≤ 1 * (N d.P d.N1 (d.j + 1) ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = _ := one_mul _
  · refine le_trans hup ?_
    rw [hNeq]
    have hR : 0 ≤ (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j) := by positivity
    rw [show (1 + δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j) =
        Real.sqrt
          (((1 + δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) ^ 2) from (Real.sqrt_sq hR).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (div_pos hnum0 hNpos)]
    have hσ2 : 0 < d.S.sigma d.j ^ 2 := pow_pos hσ 2
    have hmain : d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle ≤
        (1 + δ / 4) ^ 2 * ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
          (|(Readout.stageSetup d.pd d.j).P.A0| +
            HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) := by
      have := mul_le_mul_of_nonneg_left hnum (sq_nonneg (1 + δ / 4))
      have h2 := mul_le_mul_of_nonneg_right hhi hXpos.le
      linarith only [this, h2]
    have e : ((1 + δ / 4) * (N d.P d.N1 (d.j + 1) / d.S.sigma d.j)) ^ 2 *
        (((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
          (|(Readout.stageSetup d.pd d.j).P.A0| +
            HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
            N d.P d.N1 (d.j + 1)) =
        (N d.P d.N1 (d.j + 1) / d.S.sigma d.j ^ 2) * ((1 + δ / 4) ^ 2 *
          ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
            Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
            (|(Readout.stageSetup d.pd d.j).P.A0| +
              HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)))) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hmain (div_nonneg hNpos.le hσ2.le)
    have e2 : N d.P d.N1 (d.j + 1) / d.S.sigma d.j ^ 2 *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        N d.P d.N1 (d.j + 1) * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by field_simp
    rw [e2] at this
    exact this

end GrowthPlanting
end StageAux
end Skeleton
end AffineCore
