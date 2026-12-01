/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.Stage2QuietBlend
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.BlendBridge

import AffineCore.Skeleton.Construction.StageAnalysis.BlendStanding
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
public import AffineCore.Skeleton.Framework.StageAux.BlendTrackReadback

/-!
# Step B in box form from the stage conclusions

We derive Step B of Lemma S in box form (`StageAnalysis.BlendBox`, the blend of a later stage) from
the conclusions of the stage schema for a datum in standing. The new ingredient is the tracking in
box form (`track_box_of_conclusions`): along every member of the kick family, during the blend the
coefficients `a` and `b` of the newest layer stay positive (`coef_pos_state`,
`coef_pos_of_conclusions`), the amplitudes stay negative, the gain since `t_a` stays in
`[1, e^(GallHi)]`, and `Ω` stays within the box factors of the growing mode. The other parts come
from `AffineCore.Construction.StageAnalysis.BlendStanding`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendBox

open AffineCore AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol
    AffineCore.Protocol.StageSetup
open AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric
open AffineCore.Construction.StageAnalysis.BlendStanding
open AffineCore.Construction.StageAnalysis.GrowthRun

/-- Along the pre-steer trajectory, when it stays in the recovered blend boxes and starts from the
recovered end of growth, both coefficients `a` and `b` of the newest layer are positive on
`[t_a, t_1]`. -/
private theorem coef_pos_state (d : LeafData) (hst : GenStanding d)
    (hsol : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).U d.pd.th)
      ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hpre0 : (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
      blendStart d.pd d.j)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    (hta : (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) :
    ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      0 < Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P t
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)
          (Fin.last d.j) ∧
        0 < Readings.bcoef (setupAt d.pd d.j).P ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)
          (Fin.last d.j) := by
  have hj : 1 ≤ d.j := hst.one_le
  have hP : d.P.Admissible := hst.hP
  set pd := d.pd
  set ta : ℝ := (setupAt pd d.j).ta pd.pr pd.th
  set t1 : ℝ := (setupAt pd d.j).t1 pd.pr pd.th
  set x : ℝ → StageState (d.j + 1) := (setupAt pd d.j).preSteer pd.pr pd.th
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have hsig : ∀ kk : Fin (d.j + 1), kk.val + 1 ≤ d.j → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  obtain ⟨-, hL_phiLo, hL_phiHi, hL_bLo, -, -, -, -⟩ := hTL
  intro t ht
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
  have hΦP : ∀ s ∈ Icc ta t1, |tiltIdx (setupAt pd d.j).P (x s) (prevIdx d.j)| ≤
      d.cB.phiPrevR * tiltScaleAt pd d.j := by
    intro s hs
    have hR' := (Boxes.ofList_inRecovered _ _ _).1 (hpre s hs)
    have h0 := hR'.2 _ (spec_phiPrevB_mem d.cB pd d.j)
    simp only [specPhiPrevB] at h0
    exact abs_le.2 ⟨by linarith [h0.1], h0.2⟩
  have hta_mem : (setupAt pd d.j).tin ≤ ta := hta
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
  set aHi := RecoverBPampBoxes.acoefHiBlend d.cG d.cB pd d.j
  have hacHi : ∀ s ∈ Icc ta t1,
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) ≤ aHi :=
    fun s hs ↦ Skeleton.StageAux.RecoverBPampBoxes.acoef_top_le_blend d.cG d.cB pd d.j hj s (x s)
      hthz hthl (hx.mem s hs)
      hη hL.Nlay_pos hL.Nlay_eq hL.chiLo_pos hL.ang_lo hL.ang_hi hsig hGs (hA s hs)
  have hWin := BlendReadings.blendWindows_of_assumed hP d.W d.N1 d.k d.cG d.cB d.j hj hL hx
      hbs.symm hGs hA hw hsig
    hΦP hacHi
  exact ⟨hL.aLo_pos.trans_le (hWin.acoef_lo t ht), hL_bLo.trans_le (hWin.bcoef_lo t ht)⟩

/-- Positivity of `a` and `b` for the family readout: at every kick strength in `[0, λ_max]` and
every `t ∈ [t_a, t_1]` up to a time `t'` where the bootstrap boxes `BootB` hold, both coefficients
of the newest layer are positive. -/
private theorem coef_pos_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) {l : ℝ}
    (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax) {t' : ℝ}
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t') :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ((Readout.stageSetup d.pd d.j).t1
      d.pd.pr d.pd.th),
      t ≤ t' →
        0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) t ∧
        0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) t := by
  obtain ⟨hsol, hpre0, hpre, hGs, -, hfam, hta, ht1⟩ := trackInputs_of_conclusions d hst hC
  have hpos := coef_pos_state d hst hsol hpre0 hpre hGs hta hTL
  obtain ⟨-, -, -, -, etin, -⟩ := BootBReadback.ctx_times d hst hC
  simp only [BoxesGeneric.setupAt] at hpos hfam hta ht1
  intro t ht htt'
  have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
    ⟨by rw [etin]; exact hta.trans ht.1, ht.2.trans ht1⟩
  have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
  have hft := hfam l hl ⟨hta.trans ht.1, ht.2⟩
  have ea := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
    (charts_of_bootB d hB ⟨hw.1, htt'⟩)
  have eb := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
  rw [Fin.val_last] at ea eb
  rw [ea, eb, hpd, hft]
  exact hpos t ht

/-- The tracking in box form for every member of the kick family, from the stage conclusions and the
tracking letters. -/
private theorem track_box_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) :
    ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTrackBox d.W d.L d.P d.eps d.epsS d.N1 d.k
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  obtain ⟨-, hpre0, hpre, -, hhit, hfam, hta, ht1⟩ := trackInputs_of_conclusions d hst hC
  obtain ⟨-, hta1, -, -, etin, -⟩ := BootBReadback.ctx_times d hst hC
  simp only [BoxesGeneric.setupAt] at hpre0 hpre hhit hfam hta ht1
  intro l hl t' _ hBJ hH hB htA ht1' hsub t ht
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) l with hR
  have hcB : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq
  have sd := hst.steerData
  have sc := hst.boxFacts.scales
  have eA : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) =
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := by
    rfl
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) =
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rfl
  have htw : t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) := by
    refine ⟨?_, ?_⟩
    · have := ht.1; rw [← eA]; exact this
    · have := ht.2.trans ht1'; rw [← e1]; exact this
  have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
  have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
    ⟨by rw [etin]; exact hta.trans htw.1, htw.2.trans ht1⟩
  have hw0 : Readout.tIn d.pd d.j ≤ Readout.tIn d.pd d.j ∧ Readout.tIn d.pd d.j ≤
      Readout.tB d.pd d.j :=
    ⟨le_rfl, hw.1.trans hw.2⟩
  have hwa : Readout.tIn d.pd d.j ≤ (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∧
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j :=
    ⟨by rw [etin]; exact hta, (hta1.trans ht1)⟩
  set y := (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t
  have hft : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l t = y :=
    hfam l hl ⟨hta.trans htw.1, htw.2⟩
  have hfa : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) =
      blendStart d.pd d.j := by rw [hfam l hl ⟨hta, hta1⟩]; exact hpre0
  have hf0 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l
      (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0 :=
    ODE.flow_self
  have eΘ : R.Theta (d.j + 1) t = y.Theta (Fin.last d.j) := by
    have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [hR, h, hpd, hft]
  have eΩ : R.Omega (d.j + 1) t = y.Omega (Fin.last d.j) := by
    have h := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [hR, h, hpd, hft]
  have ePa : R.Pamp (d.j + 1) (R.tA (d.j + 1)) = (Readout.stageSetup d.pd d.j).inp.target := by
    have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k l hwa (Fin.last d.j)
    simp only [Fin.val_last] at h
    change -(R.Theta (d.j + 1) ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))) = _
    rw [eA, hR, h, hpd, hfa, ← hhit]; rfl
  have eΘ0 : R.Theta (d.j + 1) (R.tIn (d.j + 1)) =
      (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) := by
    have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k l hw0 (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [hR, famR_tIn, ← etin, h, hpd, ← hf0, ← etin]
  have eu0 : Real.sqrt (R.bcoef d.P d.N1 (d.j + 1) (R.tIn (d.j + 1)) /
        R.acoef d.P d.N1 d.k (d.j + 1) (R.tIn (d.j + 1))) = ustarAt d.pd d.j := by
    have ea0 := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k l hw0 (Fin.last d.j)
      (charts_of_bootB d hB ⟨le_rfl, by rw [etin]; exact hta.trans (htw.1.trans ht.2)⟩)
    have eb0 := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k l hw0 (Fin.last d.j)
    rw [Fin.val_last] at ea0 eb0
    unfold ustarAt BoxesGeneric.setupAt Readings.ustar
    rw [hR, famR_tIn, ← etin, ea0, eb0, hpd, ← hf0, ← etin]
  have hrec := hpre t htw
  have htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target := hst.initBS.b_target_pos
  obtain ⟨p1, p2⟩ := SteerCharts.bound_of_inRecovered_blend hrec (spec_PampTopB_mem d.cB d.pd d.j)
  have p1' : d.cB.pTopLoR ≤
      Readings.Pamp y (Fin.last d.j) / (Readout.stageSetup d.pd d.j).inp.target := p1
  have p2' : Readings.Pamp y (Fin.last d.j) / (Readout.stageSetup d.pd d.j).inp.target ≤
      d.cB.pTopHiR := p2
  have hpR : d.cB.pTopLoR = 1 := by rw [hcB]; rfl
  have hpH : d.cB.pTopHiR = Real.exp d.W.GallHi := by rw [hcB]; rfl
  have ePt : R.Pamp (d.j + 1) t = Readings.Pamp y (Fin.last d.j) := by
    change -(R.Theta (d.j + 1) t) = -(y.Theta (Fin.last d.j)); rw [eΘ]
  have hPlo : (Readout.stageSetup d.pd d.j).inp.target ≤ Readings.Pamp y (Fin.last d.j) := by
    have h := p1'; rw [hpR, le_div_iff₀ htarget, one_mul] at h; exact h
  have hP : 0 < Readings.Pamp y (Fin.last d.j) := htarget.trans_le hPlo
  have hΘneg : y.Theta (Fin.last d.j) < 0 := by unfold Readings.Pamp at hP; linarith
  have hclamp : y.Theta (Fin.last d.j) ≤ -(seedAmpAt d.pd d.j / 2) := by
    have hc := sd.clamp
    rw [hpR, one_mul] at hc
    unfold Readings.Pamp at hPlo
    simp only [LeafData.pd] at hc hPlo ⊢
    linarith
  obtain ⟨r0, r1⟩ := SteerCharts.bound_of_inRecovered_blend hrec
      (spec_slopeRatioB_mem d.cB d.pd d.j)
  have r0' : d.cB.rLoR ≤ y.Omega (Fin.last d.j) /
      (ustarAt d.pd d.j * min (y.Theta (Fin.last d.j)) (-(seedAmpAt d.pd d.j / 2))) := r0
  have r1' : y.Omega (Fin.last d.j) /
      (ustarAt d.pd d.j * min (y.Theta (Fin.last d.j)) (-(seedAmpAt d.pd d.j / 2))) ≤
        d.cB.rHiR := r1
  have hrLo : d.cB.rLoR = (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) := by
    rw [hcB]; rfl
  have hrHi : d.cB.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hcB]; rfl
  have hmin : min (y.Theta (Fin.last d.j)) (-(seedAmpAt d.pd d.j / 2)) = y.Theta (Fin.last d.j) :=
    min_eq_left hclamp
  have hus0 := sc.ustar_pos
  have hden : ustarAt d.pd d.j * y.Theta (Fin.last d.j) < 0 := mul_neg_of_pos_of_neg hus0 hΘneg
  have hΩneg : y.Omega (Fin.last d.j) < 0 := by
    have h0 := r0'; rw [hmin] at h0
    have hpos : 0 < y.Omega (Fin.last d.j) / (ustarAt d.pd d.j * y.Theta (Fin.last d.j)) :=
      sd.slope_pos.trans_le h0
    exact (div_pos_iff.1 hpos).elim (fun h ↦ absurd h.2 (not_lt.2 hden.le)) (fun h ↦ h.1)
  have hΩle : |y.Omega (Fin.last d.j)| ≤
      d.cB.rHiR * ustarAt d.pd d.j * Readings.Pamp y (Fin.last d.j) := by
    have h1 := r1'; rw [hmin] at h1
    rw [abs_of_neg hΩneg]
    have h := (div_le_iff_of_neg hden).1 h1
    unfold Readings.Pamp
    nlinarith
  have eS0 : -|R.Theta (d.j + 1) (R.tIn (d.j + 1))| / 2 = -(seedAmpAt d.pd d.j / 2) := by
    have hx0neg : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) < 0 := by
      have := (top_planting_neg d hst).1
      rwa [Protocol.StageSetup.StageLeaves.virtualGrowth_self] at this
    rw [eΘ0, abs_of_neg hx0neg]
    unfold seedAmpAt BoxesGeneric.setupAt Readings.Pamp
    ring
  obtain ⟨ha, hb⟩ := coef_pos_of_conclusions d hst hC hTL hl hB t htw ht.2
  refine ⟨ha, hb, by rw [eΘ]; exact hΘneg, by rw [eΩ]; exact hΩneg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ePt, ePa, ← hpR]; exact p1'
  · rw [ePt, ePa, ← hpH]; exact p2'
  · rw [eΩ, eΘ, eu0, eS0, ← hrLo]; exact r0'
  · rw [eΩ, eΘ, eu0, eS0, ← hrHi]; exact r1'
  · rw [eΩ, eu0, ePt, ← hrHi]; exact hΩle

/-- Step B in box form for every member of the kick family, from the stage conclusions and the
tracking letters. -/
theorem blendBox_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) :
    ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendBox d.W d.L d.P d.eps d.epsS d.N1 d.k
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  obtain ⟨hpre, hfam, hfamG, hta, hta1, ht1⟩ := bridgeInputs_of_conclusions d hst hC
  have hKus : 0 ≤ 2 * d.L.kGyr := mul_nonneg (by norm_num) hst.hL.kGyr_pos.le
  have hdata := data_of_conclusions d hst hC hKus (us0_window_gyr d hst) hst.hDom.kV0_dom2
  intro l hl t'
  exact ⟨BlendBridge.blendPrev_of_recovered d hst hpre hfam hta ht1
      (fun h2 ↦ Stage2QuietBlend.parent_quiet_blend d hst (by omega) hC) l hl t',
    BlendBridge.blendDrift_of_recovered d hst hpre hfam hfamG hta hta1 ht1 l hl t',
    track_box_of_conclusions d hst hC hTL l hl t', hdata l hl⟩

end AffineCore.Construction.StageAnalysis.BlendBox
