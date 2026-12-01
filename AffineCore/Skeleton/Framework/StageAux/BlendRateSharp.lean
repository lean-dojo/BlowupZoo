/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Construction.OrderChoice

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.BlendParentSharp
public import AffineCore.Skeleton.Framework.StageAux.BlendParentSharpSizes
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The sharp blend rates from their two budget lines

`rateSharp_of_lines` proves `BlendTrackReadback.RateSharp d` for leaf data in standing: along the
recovered blend run of stage `j ≥ 2`, the coefficients `acoef` and `bcoef` of the new layer change
at logarithmic rate at most `kLogCoef frakS`. It assumes the two budget lines `RateSharpLines d`.
The proof combines the sharp rate of `acoef` (`BlendAcoefRate`), the sharp bounds on the previous
layer (`BlendParentSharp`) and the rate of `bcoef` through the feedback difference
(`BlendReadings`).
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore.Skeleton.StageAux.BlendParentSharp

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.RecoverBLeaves

/-- For leaf data `d` in standing, the budget lines `RateSharpLines d` (needed only when `d.j ≥ 2`)
give the sharp blend rates `BlendTrackReadback.RateSharp d` of `acoef` and `bcoef`. -/
theorem rateSharp_of_lines (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hLines2 : 2 ≤ d.j → RateSharpLines d) : BlendTrackReadback.RateSharp d := by
  intro hsol hpre0 hpre hGs hhit hSB hTL _ hj2
  have hLines := hLines2 hj2
  have hj : 1 ≤ d.j := hst.one_le
  have hP : d.P.Admissible := hst.hP
  set pd := d.pd
  set ta : ℝ := (setupAt pd d.j).ta pd.pr pd.th with hta_def
  set t1 : ℝ := (setupAt pd d.j).t1 pd.pr pd.th with ht1_def
  set x : ℝ → StageState (d.j + 1) := (setupAt pd d.j).preSteer pd.pr pd.th
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthd : 0 ≤ pd.th.detLo := hst.thNonneg.det
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have hsig : ∀ kk : Fin (d.j + 1), kk.val + 1 ≤ d.j → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  set mu : ℝ := d.L.kLogCoef * d.epsS
  obtain ⟨hL_aOld, hL_phiLo, hL_phiHi, _, _, _, _, hL_budget⟩ := id hTL
  have hGam : 0 < (setupAt pd d.j).inp.Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have ht1_eq : t1 = ta + 1 / (setupAt pd d.j).inp.Gam := by rfl
  have hta_lt : ta < t1 := by rw [ht1_eq]; linarith [one_div_pos.2 hGam]
  have hta01 : ta ∈ Icc ta t1 := ⟨le_rfl, hta_lt.le⟩
  have hx : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th) ((setupAt pd d.j).U pd.th)
      ta t1 x := hsol
  have hbs : blendStart pd d.j = x ta := hpre0.symm
  have hwf := BoxesGenericWF.blendBoxes_wellFormed d.cB pd d.j hj hst.thNonneg hst.boxFacts.insideB
    hst.boxFacts.strictB hst.boxFacts.scales
  have hA : ∀ s ∈ Icc ta t1, (blendBoxes d.cB pd d.j).InAssumed (x s) := by
    intro s hs i
    have hR := hpre s hs
    exact ⟨(hwf.lo_strict i).le.trans (hR.2 i).1, (hR.2 i).2.trans (hwf.hi_strict i).le⟩
  have hNP : (setupAt pd d.j).P.Nlay (Fin.last d.j) = (setupAt pd d.j).inp.Nlay := by
    have h1 := ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega)
    rw [(Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).2.2.2.2.2.2,
      ← ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j] at h1
    exact h1
  have hNinp : 0 < (setupAt pd d.j).inp.Nlay := by rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hs0' : 0 ≤ tiltScaleAt pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hnum : 0 < (1 - d.cB.carried.aPrevTolA) * sigAt pd (d.j - 1) ^ 2 *
      Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt pd d.j) -
      |(setupAt pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB pd d.j := hst.initBS.rb_num_pos
  have hL : BlendReadings.TrackLetters d.cG d.cB pd d.j :=
    { aPrev_le_one := hst.initBS.rb_aPrevTolA_le_one
      chiHi_pos := hst.hitsGap.chiHiR_pos
      chiLo_pos := hst.initBS.s_chiLo_pos
      ang_lo := hst.initBS.rb_angle_nonneg
      ang_hi := hst.initBS.rb_angle_le
      num_nonneg := hnum.le
      aLo_pos := by
        unfold RecoverBPampBoxes.acoefLoBlend
        exact div_pos hnum (mul_pos hNinp (mul_pos hst.hitsGap.chiHiR_pos (Real.exp_pos _)))
      phiLo_nonneg := hL_phiLo.le
      phiHi_le := hL_phiHi.le
      Nlay_pos := hNinp
      Nlay_eq := hNP
      scale_nonneg := hs0' }
  have hUta : blendStart pd d.j ∈ StageField.Uopen pd.th (setupAt pd d.j).P := by
    rw [hbs]; exact hx.mem ta hta01
  have hcb : SteerCharts.BlendChartBudgetA d.cB pd d.j :=
    ChartBudgetsOfStanding.blendChartBudgetA_of_standing _ hst
  have hΦP : ∀ s ∈ Icc ta t1, |tiltIdx (setupAt pd d.j).P (x s) (prevIdx d.j)| ≤
      d.cB.phiPrevR * tiltScaleAt pd d.j := by
    intro s hs
    have hR' := (Boxes.ofList_inRecovered _ _ _).1 (hpre s hs)
    have h0 := hR'.2 _ (spec_phiPrevB_mem d.cB pd d.j)
    simp only [specPhiPrevB] at h0
    exact abs_le.2 ⟨by linarith [h0.1], h0.2⟩
  have hta_mem : (setupAt pd d.j).tin ≤ ta := (ODE.hitTime_mem hst.initBS.b_tin_le_thor).1
  have hw : ∀ s ∈ Icc ta t1, Readings.ramp pd.pr.eta (setupAt pd d.j).P s (prevIdx d.j) = 1 := by
    intro s hs
    have hprev : (prevIdx d.j : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ := Fin.ext (by simp [prevIdx])
    rw [hprev]
    unfold setupAt
    rw [← (Bridge.stage_times_eq pd d.j).2.2.2.2.2.2]
    change Readings.ramp d.P.eta (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P s
        ⟨d.j - 1, by omega⟩ = 1
    rw [← ReadoutDict.readout_ramp_succ d.W d.P d.N1 d.k d.j ⟨d.j - 1, by omega⟩ s]
    refine SteerSystemBridge.ramp_eq_one_of_hypH hst.hH hP.eta_one ?_ (d.j - 1 + 1)
      (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    change (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) ≤ s
    rw [Bridge.readout_tIn_succ]
    change (setupAt pd d.j).tin ≤ s
    exact hta_mem.trans hs.1
  have hxF : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th)
      ((setupAt pd d.j).U pd.th) ta t1 x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0 : ∀ kk : Fin (d.j + 1), 0 < Readings.zeta (setupAt pd d.j).P (x ta) kk 1 := by
    intro kk
    rw [← hbs]
    exact HitsFromBoxes.zeta2_pos_of_confining
        ((BoxesGrowth.inRecovered_iff d.cG.box (setupAt pd d.j).P
      (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j) _).1 hGs).1 kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd hxF hA hch0
  have hNall : ∀ kk : Fin (d.j + 1), 0 < (setupAt pd d.j).P.Nlay kk := by
    intro kk
    rw [show (setupAt pd d.j).P.Nlay kk = N d.P d.N1 (kk.val + 1) from
      ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j kk]
    exact AffineCore.Construction.Cascade.OrderChoice.N_pos d.P
        (zero_lt_one.trans hst.hN1) _ (by omega)
  have hstart := BlendCaps.vthTop_window_of_growthRecovered (cG := d.cG) hj hGs
  have hVcap : ∀ s ∈ Icc ta t1, |varthetaIdx (setupAt pd d.j).P (x s) (Fin.last d.j)| ≤
      BlendCaps.vthTopCap d.cG d.cB pd d.j := fun s hs ↦
    BlendCaps.abs_vthTop_le_vthTopCap (hA s hs) hL.scale_nonneg hstart
  have hcone : d.cB.phiPrevA * tiltScaleAt pd d.j +
      BlendCaps.vthTopCap d.cG d.cB pd d.j < Real.pi / 2 :=
    hst.initBS.b1_phiPrev_cone
  have hσ' : ∀ i : ℕ, i + 2 ≤ d.j → 0 ≤ sigAt pd i := fun i hi ↦
    (hst.boxFacts.scales.sig i (by omega)).le
  have hα0 : 0 ≤ BlendTiltPrevRate.phiPrevAlphaB d.cG d.cB pd d.j :=
    BlendTiltPrevRate.phiPrevAlphaB_nonneg d.cG d.cB d.j hcb hσ' (hA ta hta01)
      (hVcap ta hta01) hcone
  have hf0 : 0 ≤ BlendTiltPrevRate.phiPrevForcingB d.cG d.cB pd d.j :=
    BlendTiltPrevRate.phiPrevForcingB_nonneg d.cG d.cB d.j hj hcb hσ' (hA ta hta01)
      (hVcap ta hta01) hcone
  have hrate : ∀ s ∈ Ioo ta t1,
      |-(StageField.control pd.pr (setupAt pd d.j).P (setupAt pd d.j).clock
          ((setupAt pd d.j).frozenWith pd.pr pd.th 0 0 0) s (x s)) -
        Readings.SigmaIdx pd.pr.eta (setupAt pd d.j).P s (x s) (prevIdx d.j)| ≤
        BlendTiltPrevRate.phiPrevAlphaB d.cG d.cB pd d.j * |tiltIdx (setupAt pd d.j).P (x s)
          (prevIdx d.j)| +
          BlendTiltPrevRate.phiPrevForcingB d.cG d.cB pd d.j := fun s hs ↦
    BlendTiltPrevRate.rate_le_named hP d.cG d.cB d.j hj hcb hσ' s (hA s (Ioo_subset_Icc_self hs))
      (hVcap s (Ioo_subset_Icc_self hs)) hcone (hcharts s (Ioo_subset_Icc_self hs))
  have hαℓ : BlendTiltPrevRate.phiPrevAlphaB d.cG d.cB pd d.j * (t1 - ta) ≤ 1 := by
    have h := hst.initBS.b1_phiPrev_alpha
    have hlen : t1 - ta = 1 / (setupAt pd d.j).inp.Gam := by rw [ht1_eq]; ring
    rw [hlen]
    exact h
  have hrec := (BoxesGrowth.inRecovered_iff d.cG.box (setupAt pd d.j).P
    (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j) _).1 hGs
  obtain ⟨-, hφ0, -, -, hΩ0b, -⟩ := hrec
  have h0 : tiltIdx (setupAt pd d.j).P (x ta) (prevIdx d.j) = 0 := by
    have hR : d.cG.box.phiPrevR = 0 := hst.hcG.phiPrevR_zero
    change -(d.cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j).varpi) ≤
        tiltIdx (setupAt pd d.j).P (blendStart pd d.j) (prevIdx d.j) ∧
      tiltIdx (setupAt pd d.j).P (blendStart pd d.j) (prevIdx d.j) ≤
        d.cG.box.phiPrevR * (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j).varpi at hφ0
    rw [hbs, hR, zero_mul, neg_zero] at hφ0
    exact le_antisymm hφ0.2 hφ0.1
  have hΩ0 : (x ta).Omega (prevIdx d.j) = 0 := by
    rw [hst.hcG.OmPrevLoR_zero, hst.hcG.OmPrevHiR_zero, zero_mul, neg_zero, hbs] at hΩ0b
    exact le_antisymm hΩ0b.2 hΩ0b.1
  have hσp : 0 < sigAt pd (d.j - 1) := hst.boxFacts.scales.sig (d.j - 1) (by omega)
  have hNprev : 0 ≤ (setupAt pd d.j).P.Nlay (prevIdx d.j) := (hNall _).le
  have hΦ := phiPrev_sharp_of_rate pd d.j hj hthz hx h0 hα0 hf0 hrate hαℓ
  have hW := omegaPrev_sharp_of_rate d.cB pd d.j hj hthz hx hA h0 hΩ0 hα0 hf0 hrate hαℓ hσp hNprev
  have hlen1 : t1 - ta = 1 / (setupAt pd d.j).inp.Gam := by rw [ht1_eq]; ring
  have ePhi : BlendTiltPrevRate.phiPrevForcingB d.cG d.cB pd d.j * (t1 - ta) * Real.exp 1 =
      PhiSharp d.cG d.cB pd d.j := by rw [hlen1]; rfl
  have eOm : (1 + d.cB.carried.aPrevTolA) * sigAt pd (d.j - 1) ^ 2 *
      (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB pd d.j * (t1 - ta) * Real.exp 1) * (t1 - ta) =
      OmSharp d.cG d.cB pd d.j := by rw [ePhi, hlen1]; rfl
  have hΦ' : ∀ s ∈ Icc ta t1, |tiltIdx (setupAt pd d.j).P (x s) (prevIdx d.j)| ≤
      PhiSharp d.cG d.cB pd d.j :=
    fun s hs ↦ (hΦ s hs).trans_eq ePhi
  have hW' : ∀ s ∈ Icc ta t1, |(x s).Omega (prevIdx d.j)| ≤ OmSharp d.cG d.cB pd d.j :=
    fun s hs ↦ (hW s hs).trans_eq eOm
  have hΦbox : PhiSharp d.cG d.cB pd d.j ≤ d.cB.phiPrevR * tiltScaleAt pd d.j :=
    hst.initBS.b1_phiPrev_f0
  have hΦRlt : d.cB.phiPrevR * tiltScaleAt pd d.j < Real.pi / 2 := by
    have hRA : d.cB.phiPrevR < d.cB.phiPrevA := hst.boxFacts.strictB.phiPrev
    have h1 := mul_le_mul_of_nonneg_right hRA.le hs0'
    have h2 : d.cB.phiPrevA * tiltScaleAt pd d.j < Real.pi / 2 := by
      have hV0 : 0 ≤ BlendCaps.vthTopCap d.cG d.cB pd d.j := (abs_nonneg _).trans (hVcap ta hta01)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hΦ0 : 0 ≤ PhiSharp d.cG d.cB pd d.j := (abs_nonneg _).trans (hΦ' ta hta01)
  have hcPs : 0 < Real.cos (PhiSharp d.cG d.cB pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hΦbox hΦRlt⟩
  have hΦpi : PhiSharp d.cG d.cB pd d.j ≤ Real.pi := by
    linarith [Real.pi_pos, lt_of_le_of_lt hΦbox hΦRlt]
  have hwin0 := BlendReadings.tiltTop_window_blend d.cG d.cB pd d.j hj (x ta) hGs
      (hA ta hta01) (hΦP ta hta01)
  have hphiHi2 : BlendReadings.phiTopHiBlend d.cG d.cB pd d.j ≤ Real.pi / 2 := hL_phiHi.le
  have hphiLo_lt : BlendReadings.phiTopLoBlend d.cG d.cB pd d.j < Real.pi := by linarith
  set s0 := Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB pd d.j) with hs0def
  have hs0 : 0 < s0 := by rw [hs0def]; exact Real.sin_pos_of_pos_of_lt_pi hL_phiLo hphiLo_lt
  have hsin : ∀ s ∈ Ioo ta t1, s0 ≤
      Real.sin (BoxesGrowth.tiltChart (setupAt pd d.j).P (x s) (Fin.last d.j)) := by
    intro s hs
    obtain ⟨hlo, hhi⟩ := BlendReadings.tiltTop_window_blend d.cG d.cB pd d.j hj (x s) hGs
      (hA s (Ioo_subset_Icc_self hs)) (hΦP s (Ioo_subset_Icc_self hs))
    rw [hs0def]
    change Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB pd d.j) ≤
      Real.sin (tiltIdx (setupAt pd d.j).P (x s) (Fin.last d.j))
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hL_phiLo])
        (hhi.trans hphiHi2) hlo
  have hcT : 0 < Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hL.phiLo_nonneg, hwin0.1, hwin0.2], hL_phiHi⟩
  have hNtop : 0 < (setupAt pd d.j).P.Nlay (Fin.last d.j) := hNall _
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨a', ha', hb'⟩ := BlendAcoefRate.acoef_logRate_blend_sharp hP d.cG d.cB d.j hj
        hthl hthz hthd hL
      hst.initBS.b1_aPrevTolA_lt_one hL_aOld hsig hcb.vthOldLo_nonneg
        hcb.scale_nonneg hxF hA hcharts
      (fun r hr ↦ hw r (Ioo_subset_Icc_self hr)) hUta hGs hNall hW' s hs
    refine ⟨a', ha', hb'.trans ?_⟩
    have hapos : 0 ≤ Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) := by
      have hsI := Ioo_subset_Icc_self hs
      have hlo := RecoverBPampBoxes.acoef_top_ge_blend d.cG d.cB pd d.j hj s (x s) hthz hthl
          (hx.mem s hsI) hUta hη
        (hw s hsI) hL.Nlay_pos hL.Nlay_eq hL.aPrev_le_one hL.chiHi_pos hL.ang_lo hL.ang_hi
          hsig hL.num_nonneg
        hGs (hA s hsI)
      exact hL.aLo_pos.le.trans hlo
    exact mul_le_mul_of_nonneg_right hLines.line_a hapos
  · have hsI := Ioo_subset_Icc_self hs
    have hΔ := BlendReadings.abs_feedbackDiff_le_capWith d.cG d.cB pd d.j hj s (x s) (hcharts s hsI)
      (fun kk ↦ by unfold Readings.ramp; exact RecoverGParentCore.eta_mem_unit hP _) (hA s hsI) hGs
      hcb.vthOldLo_nonneg hcb.scale_nonneg hsig (hW' s hsI) (hΦ' s hsI) (hΦP s hsI) hcT
        hL.phiLo_nonneg hphiHi2
      hcPs hΦpi
    obtain ⟨b', hb', hbb'⟩ :=
      BlendReadings.bcoef_rate_blend hP d.W d.N1 d.k d.j hj hx hNtop.le hs hs0
      (hsin s hs) hΔ
    refine ⟨b', hb', hbb'.trans ?_⟩
    have hbpos : 0 ≤ Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j) :=
      RecoverBPampBoxes.bcoef_top_nonneg_blend d.cG d.cB pd d.j hj (x s) hNtop.le
        (hcb.scale_nonneg d.j le_rfl)
        hst.initBS.rb_phi_le hGs (hA s hsI)
    exact mul_le_mul_of_nonneg_right hLines.line_b hbpos

end AffineCore.Skeleton.StageAux.BlendParentSharp

end
