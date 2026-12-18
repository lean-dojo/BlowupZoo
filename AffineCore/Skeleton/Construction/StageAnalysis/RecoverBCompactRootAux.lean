/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.R05Rec
public import AffineCore.Skeleton.Leaves.RecoverBSlots
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactAmpAux
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactFrameAux
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactTopFrameAux
import AffineCore.Skeleton.Proofs.Leaves.LandingNegAtZero

/-!
# Compact-set recovery of the blend

We prove the leaves `BlendCompactStatement` (`rbc_root`) and `RbcFrameRec` (`rbc_frameClause`):
during the blend of stage `j + 1`, a solution from the end of growth that stays in the assumed blend
bands stays in the compact set `BoxesGeneric.blendC`, which is built on `confine`. Membership in
`confine` (`rbc_mem_confine`) asks for unit determinants, frame bounds, the amplitude and vorticity
caps, covector lengths in `[lenLo, lenHi]` and vertical components above `z2Lo`.

The argument is split into budgets. `RbcAmpBudget` collects the conditions under which the blend
bands imply the amplitude caps (`rbc_amp_clauses`), `RbcGeomBudget` those for lengths and vertical
components given anchors `lo`, `hi` for the covector lengths at `t_a` (`rbc_anchors_of`), and
`RbcFrameLetters` those for the flow maps. The `...Letters` structures are the parts that are not
automatic in standing, `rbc_ampBudget_of` and `rbc_geomBudget_of` complete them, and `rbc_pack`
assembles membership along the blend.
-/

public section

noncomputable section
open Set

namespace AffineCore.Construction.StageAnalysis.RecoverBCompactRootAux

open AffineCore.Leaves AffineCore.Protocol AffineCore.Protocol.StageSetup
open AffineCore.Skeleton.StageAux

/-- A layer index of stage `j ≥ 1` is the newest layer, the previous one, or one of the `j - 1`
older ones. -/
private theorem rbc_layer_cases {j : ℕ} (hj : 1 ≤ j) (i : Fin (j + 1)) :
    i = Fin.last j ∨ i = BoxesGeneric.prevIdx j ∨
      ∃ i' : Fin (j - 1), i = ⟨i'.val, by omega⟩ := by
  rcases Nat.lt_trichotomy i.val (j - 1) with h | h | h
  · exact Or.inr (Or.inr ⟨⟨i.val, h⟩, rfl⟩)
  · exact Or.inr (Or.inl (Fin.ext (by simp only [BoxesGeneric.prevIdx]; exact h)))
  · refine Or.inl (Fin.ext ?_)
    rw [Fin.val_last]
    have := i.isLt
    omega

/-- Membership in `confine` from its clauses: `|ψ| ≤ psiMax` and, for each layer, a unimodular flow
map with `‖M_i‖ ≤ frameK / s_i`, amplitude and vorticity within their caps, covector length in
`[lenLo, lenHi]` and vertical component at least `z2Lo ≥ 1/8`. -/
private theorem rbc_mem_confine {cc : BoxesGeneric.ConfineConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h8 : 1 / 8 ≤ cc.z2Lo) (hpsi : |x.psi| ≤ cc.psiMax)
    (hlay : ∀ i : Fin (j + 1), Mat2.det (x.M i) = 1 ∧
      ‖x.M i‖ ≤ cc.frameK / BoxesGeneric.tiltScaleAt pd i ∧
      |x.Theta i| ≤ BoxesGeneric.thetaCap cc pd j i ∧
      |x.Omega i| ≤ BoxesGeneric.omegaCap cc pd j i ∧
      cc.lenLo ≤ ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ∧
      ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ≤ cc.lenHi ∧
      cc.z2Lo ≤ (Readings.zeta (BoxesGeneric.setupAt pd j).P x i) 1) :
    x ∈ BoxesGeneric.confine cc pd j :=
  ⟨hpsi, fun i ↦ ⟨(hlay i).1, (hlay i).2.1, (hlay i).2.2.1, (hlay i).2.2.2.1, (hlay i).2.2.2.2.1,
    (hlay i).2.2.2.2.2.1, h8.trans (hlay i).2.2.2.2.2.2, fun _ ↦ (hlay i).2.2.2.2.2.2⟩⟩

/-- Conditions under which the assumed blend bands give the amplitude clauses of `confine`. -/
structure RbcAmpBudget (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    Prop where
  /-- The angle band `(1 ± psiTol) s_*` fits inside `[-psiMax, psiMax]`. -/
  psi : -cB.conf.psiMax ≤ (1 - cB.psiTolA) * BoxesGeneric.sStarAt pd ∧
    (1 + cB.psiTolA) * BoxesGeneric.sStarAt pd ≤ cB.conf.psiMax
  /-- The previous layer's vorticity letter is below `omegaK`. -/
  omPrev : cB.omPrevA ≤ cB.conf.omegaK
  /-- The older vorticity letters lie in `[-omegaK, omegaK]`. -/
  omOld : -cB.conf.omegaK ≤ cB.carried.omOldLoA ∧ cB.carried.omOldHiA ≤ cB.conf.omegaK
  /-- The edges of the newest amplitude band are nonnegative and below `thetaTopK`. -/
  pTop : 0 ≤ cB.pTopLoA ∧ cB.pTopHiA ≤ cB.conf.thetaTopK
  /-- The slope tolerance keeps `1 + μ` nonnegative. -/
  slopeMu : 0 ≤ 1 + cB.slopeMu
  /-- The newest vorticity allowed by the slope band fits under its cap. -/
  omTop : (1 + cB.slopeMu) * BoxesGeneric.ustarAt pd (j + 1)
      * max (cB.pTopHiA * (BoxesGeneric.setupAt pd (j + 1)).inp.target)
          (BoxesGeneric.seedAmpAt pd (j + 1) / 2)
    ≤ BoxesGeneric.omegaCap cB.conf pd (j + 1) (Fin.last (j + 1))
  /-- The lower length edge of `confine` is positive. -/
  lenLo_pos : 0 < cB.conf.lenLo
  /-- All layer frequencies of the stage are positive. -/
  nlay_pos : ∀ i : Fin (j + 1 + 1), 0 < (BoxesGeneric.setupAt pd (j + 1)).P.Nlay i
  /-- The previous layer's amplitude cap from its ratio box fits under `thetaMax`. -/
  thetaPrev : (1 + cB.carried.aPrevTolA) * BoxesGeneric.sigAt pd j ^ 2
      / ((BoxesGeneric.setupAt pd (j + 1)).P.Nlay (BoxesGeneric.prevIdx (j + 1)) * cB.conf.lenLo)
    ≤ cB.conf.thetaMax
  /-- The older layers' amplitude caps from their ratio boxes fit under `thetaMax`. -/
  thetaOld : ∀ i : Fin j, (1 + cB.carried.aOldTolA) * BoxesGeneric.sigAt pd i ^ 2
      / ((BoxesGeneric.setupAt pd (j + 1)).P.Nlay ⟨i.val, by omega⟩ * cB.conf.lenLo)
    ≤ cB.conf.thetaMax

open AffineCore.Construction.StageAnalysis.RecoverBCompactAmpAux in
/-- In the assumed blend bands, with covector lengths at least `lenLo`, the angle and every layer's
amplitude and vorticity are within the caps of `confine`. -/
private theorem rbc_amp_clauses {cB : BoxesGeneric.BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hB : RbcAmpBudget cB pd j) (hsc : BoxesGeneric.ScalesPos pd (j + 1))
    (htgt : 0 < (BoxesGeneric.setupAt pd (j + 1)).inp.target)
    {x : StageState (j + 1 + 1)} (h : (BoxesGeneric.blendBoxes cB pd (j + 1)).InAssumed x)
    (hlen : ∀ i : Fin (j + 1 + 1),
      cB.conf.lenLo ≤ ‖Readings.zeta (BoxesGeneric.setupAt pd (j + 1)).P x i‖) :
    |x.psi| ≤ cB.conf.psiMax ∧ ∀ i : Fin (j + 1 + 1),
      |x.Theta i| ≤ BoxesGeneric.thetaCap cB.conf pd (j + 1) i ∧
        |x.Omega i| ≤ BoxesGeneric.omegaCap cB.conf pd (j + 1) i := by
  have hj : 1 ≤ j + 1 := Nat.succ_pos j
  refine ⟨rbca_psi_of_box h hB.psi, fun i ↦ ?_⟩
  rcases rbc_layer_cases hj i with rfl | rfl | ⟨i', rfl⟩
  · exact ⟨rbca_Theta_top_of_box h htgt hB.pTop,
      rbca_Omega_top_of_box h htgt hsc.ustar_pos hsc.seedAmp_pos hB.slopeMu hB.omTop⟩
  · have hσ : 0 < BoxesGeneric.sigAt pd (j + 1 - 1) := by
      rw [Nat.add_sub_cancel]; exact hsc.sig j le_rfl
    refine ⟨rbca_Theta_prev_of_box hj h hσ (hB.nlay_pos _) hB.lenLo_pos (hlen _) ?_,
      rbca_Omega_prev_of_box hj h hσ.le hB.omPrev⟩
    have := hB.thetaPrev
    rwa [Nat.add_sub_cancel]
  · have hi' : i'.val < j := by have := i'.isLt; omega
    have hσ : 0 < BoxesGeneric.sigAt pd i' := hsc.sig i'.val (by omega)
    exact ⟨rbca_Theta_old_of_box h i' hσ (hB.nlay_pos _) hB.lenLo_pos (hlen _)
        (hB.thetaOld ⟨i'.val, hi'⟩),
      rbca_Omega_old_of_box h i' hσ.le hB.omOld⟩

/-- The amplitude conditions that standing does not give by itself: the newest vorticity and the
amplitude caps of the previous and older layers. -/
structure RbcAmpLetters (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    Prop where
  /-- The newest vorticity allowed by the slope band fits under its cap. -/
  omTop : (1 + cB.slopeMu) * BoxesGeneric.ustarAt pd (j + 1)
      * max (cB.pTopHiA * (BoxesGeneric.setupAt pd (j + 1)).inp.target)
          (BoxesGeneric.seedAmpAt pd (j + 1) / 2)
    ≤ BoxesGeneric.omegaCap cB.conf pd (j + 1) (Fin.last (j + 1))
  /-- The previous layer's amplitude cap fits under `thetaMax`. -/
  thetaPrev : (1 + cB.carried.aPrevTolA) * BoxesGeneric.sigAt pd j ^ 2
      / ((BoxesGeneric.setupAt pd (j + 1)).P.Nlay (BoxesGeneric.prevIdx (j + 1)) * cB.conf.lenLo)
    ≤ cB.conf.thetaMax
  /-- The older layers' amplitude caps fit under `thetaMax`. -/
  thetaOld : ∀ i : Fin j, (1 + cB.carried.aOldTolA) * BoxesGeneric.sigAt pd i ^ 2
      / ((BoxesGeneric.setupAt pd (j + 1)).P.Nlay ⟨i.val, by omega⟩ * cB.conf.lenLo)
    ≤ cB.conf.thetaMax

/-- In standing, every layer frequency of a stage is at least one. -/
private theorem rbc_one_le_Nlay (d : LeafData) (hst : GenStanding d) (j : ℕ) (i : Fin (j + 1)) :
    1 ≤ (Readout.stageSetup d.pd j).P.Nlay i := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  change 1 ≤ (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay i
  rw [ReadoutAlong.stageSetup_P_Nlay W P N1 k j i]
  exact ScheduleAux.one_le_N P N1 (ScheduleAux.one_le_N0 P hst.hP.one_le_A0) hst.hN1.le _

/-- The confinement constants in standing: `0 < lenLo ≤ 1 ≤ lenHi`, `z2Lo ≥ 1/8`, the values of
`frameK` and `omegaK`, the formula for the frame factor, and the inequality that makes `frameK`
large enough. -/
private theorem rbc_conf_values (d : LeafData) (hst : GenStanding d) :
    0 < d.cB.conf.lenLo ∧ d.cB.conf.lenLo ≤ 1 ∧ 1 ≤ d.cB.conf.lenHi ∧ 1 / 8 ≤ d.cB.conf.z2Lo ∧
    d.cB.conf.frameK = BoxesGeneric.frameKOf d.W ∧
    d.cB.conf.omegaK = 2 * max d.W.CW d.W.CWall ∧
    BoxesGeneric.frameFactor d.W = (d.cB.conf.lenHi / d.cB.conf.lenLo) *
      (2 + 16 * (d.cB.conf.lenHi / d.cB.conf.lenLo) ^ 2 * max d.W.CW d.W.CWall) ∧
    (d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) + 3 + 8 * d.W.CW * d.W.CS) *
      BoxesGeneric.frameFactor d.W ^ 2 ≤ BoxesGeneric.frameKOf d.W := by
  have hcB := hst.hcBeq
  have hW := hst.hW
  have hCW0 : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS0 : 0 < d.W.CS := by linarith [hW.CS_gt]
  have hcv : 0 < d.W.cv := by
    have := hst.hPW.cv_gt; have := hW.vbar_gt
    have : d.W.vbar ≤ max d.W.vbar (d.P.cLam - 1 / 2) := le_max_left _ _
    linarith
  have hζlo : 0 < d.W.zetaLo := hW.zeta2Lo_pos.trans hW.zeta2Lo_lt_zetaLo
  have hζhi : 0 < d.W.zetaHi := by linarith [hW.zetaHi_gt]
  have hq0 : 0 ≤ BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W := by
    unfold BoxesGeneric.confLenHi BoxesGeneric.confLenLo; norm_num
  have h1 : 0 < d.cB.conf.lenLo := by
    rw [hcB]; change (0 : ℝ) < BoxesGeneric.confLenLo d.W; unfold BoxesGeneric.confLenLo; norm_num
  have h2 : d.cB.conf.lenLo ≤ 1 := by
    rw [hcB]; change BoxesGeneric.confLenLo d.W ≤ 1; unfold BoxesGeneric.confLenLo; norm_num
  have h3 : 1 ≤ d.cB.conf.lenHi := by
    rw [hcB]; change (1 : ℝ) ≤ BoxesGeneric.confLenHi d.W; unfold BoxesGeneric.confLenHi; norm_num
  have h4 : 1 / 8 ≤ d.cB.conf.z2Lo := by rw [hcB]; change (1 : ℝ) / 8 ≤ 1 / 4; norm_num
  refine ⟨h1, h2, h3, h4, by rw [hcB]; rfl, by rw [hcB]; rfl, by rw [hcB]; rfl, ?_⟩
  change _ ≤ (d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) + 3 + 8 * d.W.CW * d.W.CS) *
      BoxesGeneric.frameFactor d.W ^ 2 + _ + _
  have hA : 0 ≤ d.W.CK * (2 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) +
      8 / 3 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) ^ 3 *
      max d.W.CW d.W.CWall * d.W.CS) * (2 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo
        d.W) +
      4 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) ^ 3 * max d.W.CW d.W.CWall) ^
        2 := by
    have : 0 ≤ max d.W.CW d.W.CWall := le_max_of_le_left hCW0.le
    have hCK0 : 0 ≤ d.W.CK := by unfold StageWindows.CK; positivity
    positivity
  have hB : 0 ≤ 17 / 16 * (2 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) +
      2 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) ^ 3 *
      (4 / 3 * max d.W.CW d.W.CWall * d.W.CS + 4 * max d.W.CW d.W.CWall) +
      2 * (BoxesGeneric.confLenHi d.W / BoxesGeneric.confLenLo d.W) ^ 3 *
      (1 / 16 + max (5 / 2 + d.W.cv) (2 * d.W.CWall) * (5 / 8))) := by positivity
  linarith

/-- In standing, the amplitude letters complete to the full amplitude budget. -/
private theorem rbc_ampBudget_of (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d)
    (hL : RbcAmpLetters d.cB d.pd j) : RbcAmpBudget d.cB d.pd j := by
  have hcB := hst.hcBeq
  have hW := hst.hW
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  have hs0 : 0 < BoxesGeneric.sStarAt d.pd := hsc.sStar_pos
  have hs8 : BoxesGeneric.sStarAt d.pd ≤ 1 / 8 := by
    change Readout.tiltS d.pd 0 ≤ 1 / 8
    exact hst.hPW.sStar_le
  have htol : d.cB.psiTolA ≤ 2 := by
    rw [hcB]
    change 2 * BoxesGeneric.psiTolBase d.L d.epsS ≤ 2
    unfold BoxesGeneric.psiTolBase
    linarith [hst.hsmall.psi_window3.2]
  have hmax : d.cB.conf.psiMax = 1 := by rw [hcB]; rfl
  have hCW : 1 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hmaxCW : d.W.CW ≤ max d.W.CW d.W.CWall := le_max_left _ _
  have homK : d.cB.conf.omegaK = 2 * max d.W.CW d.W.CWall := by rw [hcB]; rfl
  have hbs : d.L.kBlendPrev * d.epsS < 1 := by
    have h1 := hst.hsmall.blend_strict
    have h2 : StageAnalysis.blendScale d.W ≤ 1 := by
      unfold StageAnalysis.blendScale
      rw [div_le_one (by linarith [hW.Cvth_gt])]
      linarith [hW.Cvth_gt]
    exact h1.trans_le h2
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hL.omTop, ?_, ?_, hL.thetaPrev, hL.thetaOld⟩
  · rw [hmax]; nlinarith
  · rw [hmax]; nlinarith
  · rw [homK, hcB]; change 2 * (d.L.kBlendPrev * d.epsS) ≤ 2 * max d.W.CW d.W.CWall; linarith
  · rw [homK, hcB]; change -(2 * max d.W.CW d.W.CWall) ≤ d.W.cW / 2; linarith [hW.cW_pos]
  · rw [homK, hcB]; change 2 * d.W.CW ≤ 2 * max d.W.CW d.W.CWall; linarith
  · rw [hcB]; change (0 : ℝ) ≤ 1 / 2; norm_num
  · rw [hcB]
    change Real.exp d.W.GallHi + 1 ≤ Real.exp (d.W.GallHi + BoxesGeneric.steerPTopExp d.W) + 2
    have hK : 0 ≤ BoxesGeneric.steerPTopExp d.W := by
      unfold BoxesGeneric.steerPTopExp
      have h1 := hW.Cvth_gt
      have h2 : 0 < d.W.Cphi :=
        (mul_pos hst.hP.cLam_pos (zero_lt_one.trans_le hst.hP.one_le_H2)).trans hst.hPW.Cphi_gt
      positivity
    have := Real.exp_le_exp.2 (le_add_of_nonneg_right hK : d.W.GallHi ≤ _)
    linarith
  · linarith [hst.boxFacts.strictB.slopeMu_pos]
  · exact (rbc_conf_values d hst).1
  · intro i
    exact zero_lt_one.trans_le (rbc_one_le_Nlay d hst (j + 1) i)

/-- Lower anchor for the covector length of layer `i` at the end of growth: the drifted lower edge
`lenLo_C e^(-rate · horizon)` for the older layers and the recovered growth edge `chiLoR` for the
newest one. -/
@[expose] def rbcLo (d : LeafData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val < j then d.C.lenLo * Real.exp
    (-(GrowthRates.rhoRateAt d.cG d.pd j i * (Readout.stageSetup d.pd j).inp.horizon))
  else d.cG.box.chiLoR

/-- Upper anchor for the covector length of layer `i` at the end of growth, the counterpart of
`rbcLo`. -/
@[expose] def rbcHi (d : LeafData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val < j then d.C.lenHi * Real.exp
    (GrowthRates.rhoRateAt d.cG d.pd j i * (Readout.stageSetup d.pd j).inp.horizon)
  else d.cG.box.chiHiR

/-- At the end of growth, when the growth states lie in their recovered boxes, every covector length
lies between the anchors `rbcLo` and `rbcHi`. -/
private theorem rbc_anchors_of (d : LeafData) (hst : GenStanding d)
    (hcb : RecoverGParent.ChartBudget d) :
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    (∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    ∀ i : Fin (d.j + 1),
      rbcLo d d.j i
          ≤ ‖Readings.zeta Sset.P (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) i‖ ∧
        ‖Readings.zeta Sset.P (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) i‖
          ≤ rbcHi d d.j i := by
  intro pd Sset hG hGsol i
  have hj := hst.one_le
  have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor :=
    ODE.hitTime_mem hst.initBS.b_tin_le_thor
  by_cases hi : i.val < d.j
  · have hwf := BoxesGrowth.growthBoxes_wellFormed_of_standing hst d.cG hst.hcG.strict
      hst.thNonneg hst.boxFacts.insideB.det hst.growthFacts.thLenLo_lt hst.growthFacts.thZ2Lo_lt
    have heq : (recordOf d).gBoxes pd d.j
        = Boxes.ofList (BoxesGrowth.growthList d.cG pd d.j) (BoxesGrowth.growthC d.cG pd d.j) := by
      obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
      rw [hn]; exact recordOf_gBoxes_succ d pd n
    have hass : ∀ t ∈ Icc Sset.tin (Sset.ta pd.pr pd.th),
        ((recordOf d).gBoxes pd d.j).InAssumed (Sset.virtualGrowth pd.pr pd.th t) := by
      intro t ht
      have h := hG t ⟨ht.1, ht.2.trans hta.2⟩
      rw [heq] at h ⊢
      exact Leaves.LandingNegAtZeroStatement.inAssumed_of_inRecovered hwf h
    have hx0 : Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 := ODE.flow_self
    have h := RecoverGParent.norm_zeta_window_of d hst hcb hta
      ⟨hGsol.mono le_rfl hta.2, hx0, hass⟩ i
      (by change i.val ≤ d.j - 1; omega) ⟨hta.1, le_rfl⟩
    simp only [rbcLo, rbcHi, ite_eq_left hi]
    exact h
  · have hlast : i = Fin.last d.j := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    have h := hG _ hta
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
    simp only [rbcLo, rbcHi, ite_eq_right hi]
    subst hlast
    revert h
    obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
    cases hn
    intro h
    exact (RecoverBCompactAux.rbc_top_anchor_of_recovered h).2

/-- Conditions under which the anchors give the length and vertical component clauses of `confine`
throughout the blend. -/
structure RbcGeomBudget (cG : BoxesGrowth.GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) (lo hi : Fin (j + 1 + 1) → ℝ) : Prop where
  /-- The chart budget of the blend. -/
  chart : SteerCharts.BlendChartBudgetA cB pd (j + 1)
  /-- The vertical component letter of the growth box is positive. -/
  z2C_pos : 0 < cG.box.z2C
  /-- The lower length edge is nonnegative. -/
  lenLo_nonneg : 0 ≤ cB.conf.lenLo
  /-- The carried upper edge of the old tilt gaps is nonnegative. -/
  vthOldHiA_nonneg : 0 ≤ cB.carried.vthOldHiA
  /-- The lower anchors are positive. -/
  lo_pos : ∀ i : Fin (j + 1 + 1), 0 < lo i
  /-- The anchors, widened by the blend drift `rbc_Delta`, stay inside `[lenLo, lenHi]`. -/
  len : ∀ i : Fin (j + 1 + 1),
    cB.conf.lenLo ≤ lo i * Real.exp (-RecoverBCompactAux.rbcDelta cB pd (j + 1) i) ∧
      hi i * Real.exp (RecoverBCompactAux.rbcDelta cB pd (j + 1) i) ≤ cB.conf.lenHi
  /-- `z2Lo` is at most `lenLo cos` of every tilt bound. -/
  z2 : ∀ i : Fin (j + 1 + 1), cB.conf.z2Lo
    ≤ cB.conf.lenLo * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound cB pd (j + 1) i)

/-- The geometric conditions that standing does not give by itself. -/
structure RbcGeomLetters (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (lo hi : Fin (j + 1 + 1) → ℝ) : Prop where
  /-- Every old tilt plus the previous layer's tilt allowance is below `π / 2`. -/
  tilt_lt : ∀ k : Fin (j + 1 + 1), k ≤ BoxesGeneric.prevIdx (j + 1) →
    cB.phiPrevA * BoxesGeneric.tiltScaleAt pd (j + 1) + BlendRates.oldTiltSumB cB pd (j + 1) k
      < Real.pi / 2
  /-- The newest layer's tilt allowance is below `π / 2`. -/
  top_lt : cB.phiTopVarpiA * BoxesGeneric.varpiAt pd (j + 1)
    + cB.phiTopSA * BoxesGeneric.tiltScaleAt pd (j + 1) < Real.pi / 2
  /-- The anchors, widened by the blend drift, stay inside `[lenLo, lenHi]`. -/
  len : ∀ i : Fin (j + 1 + 1),
    cB.conf.lenLo ≤ lo i * Real.exp (-RecoverBCompactAux.rbcDelta cB pd (j + 1) i) ∧
      hi i * Real.exp (RecoverBCompactAux.rbcDelta cB pd (j + 1) i) ≤ cB.conf.lenHi
  /-- `z2Lo` is at most `lenLo cos` of every tilt bound. -/
  z2 : ∀ i : Fin (j + 1 + 1), cB.conf.z2Lo
    ≤ cB.conf.lenLo * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound cB pd (j + 1) i)

/-- Growth factor of the flow map of layer `i` over the blend: built from the length ratio
`lenHi / lenLo` and the vorticity caps of the layers below `i` integrated over the blend length
`1 / Γ`. -/
def rbcFrameFactor (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j + 1 + 1)) : ℝ :=
  (cB.conf.lenHi / cB.conf.lenLo) * (1 + 2 * (cB.conf.lenHi / cB.conf.lenLo) ^ 2 *
      (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1 + 1),
          if k.val + 1 < i.val + 1 then BoxesGeneric.omegaCap cB.conf pd (j + 1) k else 0) *
        ((BoxesGeneric.setupAt pd (j + 1)).inp.blendLen /
          (BoxesGeneric.setupAt pd (j + 1)).inp.Gam))) +
    cB.conf.lenHi / cB.conf.lenLo

/-- Frame conditions: the frozen norm cap times the frame factor stays below `frameK / s_i`, for the
older layers and for the newest one. -/
structure RbcFrameLetters (d : LeafData) (j : ℕ) : Prop where
  /-- For each layer below the newest, the frozen norm cap times its frame factor is at most
  `frameK / s_i`. -/
  below : ∀ i : Fin (j + 1 + 1), i.val < j + 1 →
    (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd (j + 1)).normCap i * rbcFrameFactor d.cB d.pd j i
      ≤ d.cB.conf.frameK / BoxesGeneric.tiltScaleAt d.pd i
  /-- For the newest layer, the top frame bound times its frame factor is at most `frameK / s`. -/
  top : RecoverBCompactTopFrameAux.rbcATopFrameR d *
        rbcFrameFactor d.cB d.pd j (Fin.last (j + 1))
      ≤ d.cB.conf.frameK / BoxesGeneric.tiltScaleAt d.pd (Fin.last (j + 1))

/-- The vorticity mass of the layers below `i` over the blend is at most
`omegaK σ_i / (2 (1 - εs) σ_{j+1} sin s)`. -/
private theorem rbc_frameMass_le (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d)
    (i : Fin (j + 1 + 1)) :
    ((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1 + 1),
        if k.val + 1 < i.val + 1 then BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) k else 0) *
      ((BoxesGeneric.setupAt d.pd (j + 1)).inp.blendLen / (BoxesGeneric.setupAt d.pd (j +
        1)).inp.Gam)
      ≤ 2⁻¹ * d.cB.conf.omegaK * (d.S.sigma i.val / (1 - d.epsS)) /
          (d.S.sigma (j + 1) * Real.sin (BoxesGeneric.tiltScaleAt d.pd (j + 1))) := by
  obtain ⟨hGam, -, hs0, hsε, -, hbl⟩ := RecoverBCompactSchedAux.rbcs_setup_facts d hst
  rw [hj] at hGam hs0 hsε hbl
  have hεh := hst.hsmall.epss_le_half
  have homK : 0 ≤ d.cB.conf.omegaK := by
    rw [hst.hcBeq]; change 0 ≤ 2 * max d.W.CW d.W.CWall
    exact mul_nonneg (by norm_num) (le_max_of_le_left (by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]))
  have hσJ : 0 < d.S.sigma (j + 1) := hst.sigma_pos (by omega)
  have hsin : 0 < Real.sin (BoxesGeneric.tiltScaleAt d.pd (j + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hsum : ∑ k : Fin (j + 1 + 1),
      (if k.val + 1 < i.val + 1 then BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) k else 0) =
      d.cB.conf.omegaK *
        ∑ k : Fin (j + 1 + 1), (if k.val < i.val then BoxesGeneric.sigAt d.pd k else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < i.val
    · rw [ite_eq_left (by omega), ite_eq_left hk]
      unfold BoxesGeneric.omegaCap
      rw [ite_eq_right (by have := i.isLt; omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hk, mul_zero]
  have hS := RecoverBCompactSchedAux.rbcs_sum_sigAt_lt_le d hst (n := j + 1) i
    (by have := i.isLt; omega)
  rw [hsum, hbl, hGam]
  rw [one_div, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hσJ hsin).le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS homK) (by norm_num)

/-- In standing, the tilt scales of the stages up to `j + 1` lie in `(0, 1]`. -/
private theorem rbc_tilt_mem (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d) :
    ∀ i : ℕ, i ≤ j + 1 → 0 < BoxesGeneric.tiltScaleAt d.pd i ∧
      BoxesGeneric.tiltScaleAt d.pd i ≤ 1 := by
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  have hεh := hst.hsmall.epss_le_half
  intro i hi
  refine ⟨hsc.tilt i hi, ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | hi1
  · subst h0
    change Readout.tiltS d.pd 0 ≤ 1
    have : Readout.tiltS d.pd 0 ≤ 1 / 8 := hst.hPW.sStar_le
    linarith
  · obtain ⟨-, -, hS3, -⟩ := hst.hschedF (d.j + 1) hst.clockLaw
    have h := (hS3.1 (i + 1) (by omega) (by omega)).2.1
    have e : BoxesGeneric.tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) := by
      change (Readout.inputs d.pd i).sAngle = (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1
        d.k (i + 1)
      rw [Skeleton.ReadoutDict.readout_sTilt_succ]; rfl
    rw [e]; exact h.trans (by linarith)

/-- In standing, the frame factor of every layer is nonnegative. -/
private theorem rbc_frameFactor_nonneg (d : LeafData) (j : ℕ) (hj : d.j = j + 1)
    (hst : GenStanding d) (i : Fin (j + 1 + 1)) : 0 ≤ rbcFrameFactor d.cB d.pd j i := by
  obtain ⟨hGam, -, hs0, hsε, -, hbl⟩ := RecoverBCompactSchedAux.rbcs_setup_facts d hst
  rw [hj] at hGam hs0 hsε hbl
  have hεh := hst.hsmall.epss_le_half
  obtain ⟨hlen0, -, hhi1, -, -, homK, -, -⟩ := rbc_conf_values d hst
  set q := d.cB.conf.lenHi / d.cB.conf.lenLo with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef, le_div_iff₀ hlen0]; linarith
  have hCbar1 : 1 ≤ max d.W.CW d.W.CWall :=
    le_max_of_le_left (by linarith [hst.hW.CW_gt, hst.hW.vbar_gt])
  have homK0 : 0 ≤ d.cB.conf.omegaK := by rw [homK]; positivity
  have hσJ : 0 < d.S.sigma (j + 1) := hst.sigma_pos (by omega)
  have hsin : 0 < Real.sin (BoxesGeneric.tiltScaleAt d.pd (j + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  unfold rbcFrameFactor; rw [← hqdef]
  have h0 : 0 ≤ ((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1 + 1),
      if k.val + 1 < i.val + 1 then BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) k else 0) *
    ((BoxesGeneric.setupAt d.pd (j + 1)).inp.blendLen /
      (BoxesGeneric.setupAt d.pd (j + 1)).inp.Gam) := by
    rw [hbl, hGam]
    refine mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_))
      (by positivity)
    split_ifs with h
    · unfold BoxesGeneric.omegaCap
      rw [ite_eq_right (by have := i.isLt; omega)]
      exact mul_nonneg homK0 (hsc.sig k (by have := i.isLt; omega)).le
    · exact le_rfl
  positivity

/-- In standing, the top frame bound of the newest layer is at most `4 + 16 C_W C_S`. -/
private theorem rbc_topFrameR_le (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d) :
    RecoverBCompactTopFrameAux.rbcATopFrameR d ≤ 4 + 16 * d.W.CW * d.W.CS := by
  have hcG := hst.hcGeq
  have hW := hst.hW
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hσJ1 : 0 < d.S.sigma j := hst.sigma_pos (by omega)
  have hCW0 : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS0 : 0 < d.W.CS := by linarith [hW.CS_gt]
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  have ha : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hcG]; rfl
  have hb : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by rw [hcG]; rfl
  have hKG : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have h1 := hst.hsmall.blend_chi1
    have h2 : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hεs).le
    linarith
  have hhor : (Readout.inputs d.pd d.j).horizon = d.W.CS / d.S.sigma j := by
    have e : (Readout.inputs d.pd d.j).horizon =
        (Protocol.scheduleOf d.W.CS d.P d.N1 d.k (d.j + 1) (d.S.sigma (d.j - 1))
          (d.S.sigma d.j)).horizon := by
      change (Readout.inputs d.pd d.j).horizon =
        (Protocol.scheduleOf d.W.CS d.P d.N1 d.k (d.j + 1)
          ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1))
          ((Protocol.readout d.W d.P d.N1 d.k).sigma d.j)).horizon
      rw [← Skeleton.ReadoutDict.inputs_eq_scheduleOf]; rfl
    rw [e]
    change (if d.j + 1 ≤ 1 then _ else d.W.CS / d.S.sigma (d.j - 1)) = _
    rw [ite_eq_right (by omega), hj, Nat.add_sub_cancel]
  have hX : RecoverBCompactTopFrameAux.rbcATopShear d * (Readout.inputs d.pd d.j).horizon ≤
      d.W.CW * d.W.CS := by
    have hcap : ∀ k : Fin (d.j + 1), RecoverBCompactTopFrameAux.rbcATopShearCap d k ≤
        d.W.CW * (if k.val < j then BoxesGeneric.sigAt d.pd k else 0) := by
      intro k
      unfold RecoverBCompactTopFrameAux.rbcATopShearCap
      split_ifs with h1 h2 h2
      · rw [show max |d.cG.box.OmOldLoR| |d.cG.box.OmOldHiR| = d.W.CW by
          rw [hcG]; change max |d.W.cW| |d.W.CW| = d.W.CW
          rw [abs_of_pos hW.cW_pos, abs_of_pos hCW0]
          exact max_eq_right (by linarith [hW.cW_lt, hW.CW_gt, hW.vbar_gt])]
      · exfalso; omega
      · rw [show max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| = 0 by
          rw [hcG]; change max |(0 : ℝ)| |(0 : ℝ)| = 0; simp, zero_mul]
        exact mul_nonneg hCW0.le (hsc.sig k (by omega)).le
      · rw [show max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| = 0 by
          rw [hcG]; change max |(0 : ℝ)| |(0 : ℝ)| = 0; simp, zero_mul, mul_zero]
    have hsum : RecoverBCompactTopFrameAux.rbcATopShear d ≤
        2⁻¹ * (d.W.CW * (d.S.sigma j / (1 - d.epsS))) := by
      unfold RecoverBCompactTopFrameAux.rbcATopShear
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hS := RecoverBCompactSchedAux.rbcs_sum_sigAt_lt_le d hst (n := d.j)
        ⟨j, by omega⟩ (by simp; omega)
      simp only [] at hS
      calc ∑ k : Fin (d.j + 1), (if k.val + 1 < d.j + 1 then
            RecoverBCompactTopFrameAux.rbcATopShearCap d k else 0)
          ≤ ∑ k : Fin (d.j + 1), d.W.CW * (if k.val < j then BoxesGeneric.sigAt d.pd k else 0) :=
            Finset.sum_le_sum fun k _ ↦ by
              by_cases hk : k.val + 1 < d.j + 1
              · rw [ite_eq_left hk]; exact hcap k
              · rw [ite_eq_right hk, ite_eq_right (by omega), mul_zero]
        _ = d.W.CW * ∑ k : Fin (d.j + 1), (if k.val < j then BoxesGeneric.sigAt d.pd k else 0)
          := by
            rw [Finset.mul_sum]
        _ ≤ d.W.CW * (d.S.sigma j / (1 - d.epsS)) := mul_le_mul_of_nonneg_left hS hCW0.le
    rw [hhor]
    calc RecoverBCompactTopFrameAux.rbcATopShear d * (d.W.CS / d.S.sigma j)
        ≤ 2⁻¹ * (d.W.CW * (d.S.sigma j / (1 - d.epsS))) * (d.W.CS / d.S.sigma j) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = d.W.CW * d.W.CS * (2⁻¹ / (1 - d.epsS)) := by field_simp
      _ ≤ d.W.CW * d.W.CS * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one h1ε]; linarith
      _ = d.W.CW * d.W.CS := mul_one _
  have hX0 : 0 ≤ RecoverBCompactTopFrameAux.rbcATopShear d * (Readout.inputs d.pd d.j).horizon
    := by
    refine mul_nonneg ?_ (by rw [hhor]; positivity)
    unfold RecoverBCompactTopFrameAux.rbcATopShear
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs with h
    · unfold RecoverBCompactTopFrameAux.rbcATopShearCap
      split_ifs
      · exact mul_nonneg (le_max_of_le_left (abs_nonneg _)) (hsc.sig k (by omega)).le
      · refine mul_nonneg (le_max_of_le_left (abs_nonneg _)) ?_
        rw [RecoverBCompactSchedAux.rbcs_sigAt_eq]
        exact (hst.sigma_pos (by omega)).le
    · exact le_rfl
  unfold RecoverBCompactTopFrameAux.rbcATopFrameR
  rw [ha, hb]
  have hinv : (1 - d.L.kGrowthDrift * d.epsS)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ (1 - d.L.kGrowthDrift * d.epsS)⁻¹ := inv_nonneg.2 (by linarith)
  have hinv2 : (1 - d.L.kGrowthDrift * d.epsS)⁻¹ ^ 2 ≤ 4 := by nlinarith
  have hXX : (1 - d.L.kGrowthDrift * d.epsS)⁻¹ ^ 2 *
      (RecoverBCompactTopFrameAux.rbcATopShear d * (Readout.inputs d.pd d.j).horizon) ≤
      4 * (d.W.CW * d.W.CS) := mul_le_mul hinv2 hX hX0 (by norm_num)
  have hchiHi : 1 + 2 * (d.L.kGrowthDrift * d.epsS) ≤ 2 := by linarith
  have hbr : 0 ≤ 1 + 2 * (1 - d.L.kGrowthDrift * d.epsS)⁻¹ ^ 2 *
      (RecoverBCompactTopFrameAux.rbcATopShear d * (Readout.inputs d.pd d.j).horizon) := by
    positivity
  calc (1 + 2 * (d.L.kGrowthDrift * d.epsS)) * (1 + 2 * (1 - d.L.kGrowthDrift * d.epsS)⁻¹ ^ 2 *
        (RecoverBCompactTopFrameAux.rbcATopShear d * (Readout.inputs d.pd d.j).horizon)) +
        (1 - d.L.kGrowthDrift * d.epsS)⁻¹
      ≤ 2 * (1 + 2 * (4 * (d.W.CW * d.W.CS))) + 2 := by
        refine add_le_add (mul_le_mul hchiHi (by linarith) hbr (by norm_num)) hinv
    _ = 4 + 16 * d.W.CW * d.W.CS := by ring

set_option maxHeartbeats 1000000 in
-- Several `nlinarith` calls and `change`/`unfold` steps through the box caps
/-- In standing, the frame conditions hold at every stage `j + 1`. -/
private theorem rbc_frameLetters_of (d : LeafData) (j : ℕ) (hj : d.j = j + 1)
    (hst : GenStanding d) :
    RbcFrameLetters d j := by
  obtain ⟨hGam, hsL, hs0, hsε, hL1, hbl⟩ := RecoverBCompactSchedAux.rbcs_setup_facts d hst
  rw [hj] at hGam hsL hs0 hsε hL1 hbl
  rw [Nat.add_sub_cancel] at hsL
  have hcG := hst.hcGeq
  have hW := hst.hW
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hσJ : 0 < d.S.sigma (j + 1) := hst.sigma_pos (by omega)
  have hσJ1 : 0 < d.S.sigma j := hst.sigma_pos (by omega)
  set s := BoxesGeneric.tiltScaleAt d.pd (j + 1) with hsdef
  have hs1 : s ≤ 1 := by linarith
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hchord : s ≤ 4 / 3 * Real.sin s := RecoverBCompactSchedAux.rbcs_le_sin hs0 hs1
  obtain ⟨hlen0, hlen1, hhi1, -, hfK, homK, hFF, hFK1⟩ := rbc_conf_values d hst
  set q := d.cB.conf.lenHi / d.cB.conf.lenLo with hqdef
  have hCbar1 : 1 ≤ max d.W.CW d.W.CWall := le_max_of_le_left (by linarith [hW.CW_gt, hW.vbar_gt])
  have hq1 : 1 ≤ q := by rw [hqdef, le_div_iff₀ hlen0]; linarith
  have hCW0 : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS0 : 0 < d.W.CS := by linarith [hW.CS_gt]
  have hCK3 : 3 ≤ d.W.CK := by
    have hζlo : 0 < d.W.zetaLo := hW.zeta2Lo_pos.trans hW.zeta2Lo_lt_zetaLo
    unfold StageWindows.CK
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hW.zetaLo_lt_one, hW.zetaHi_gt, hζlo]
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  have htilt1 := rbc_tilt_mem d j hj hst
  have homK0 : 0 ≤ d.cB.conf.omegaK := by rw [homK]; positivity
  have hq0 : 0 ≤ q := le_trans zero_le_one hq1
  have hmassB : ∀ i : Fin (j + 1 + 1), i.val < j + 1 →
      ((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1 + 1),
          if k.val + 1 < i.val + 1 then BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) k else 0) *
        ((BoxesGeneric.setupAt d.pd (j + 1)).inp.blendLen /
          (BoxesGeneric.setupAt d.pd (j + 1)).inp.Gam) ≤ d.cB.conf.omegaK := by
    intro i hi
    refine (rbc_frameMass_le d j hj hst i).trans ?_
    have hσi : d.S.sigma i.val ≤ d.S.sigma j :=
      RecoverBCompactSchedAux.rbcs_sigma_mono d hst (by omega) (by omega)
    have hkey : d.S.sigma j / (d.S.sigma (j + 1) * Real.sin s) ≤ 4 / 3 * d.epsS := by
      rw [div_le_iff₀ (mul_pos hσJ hsin)]
      have h1 : d.S.sigma j * logGain d.P d.N1 d.k (j + 1 + 1) = s * d.S.sigma (j + 1) := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hchord hσJ.le, mul_pos hσJ hsin, hL1]
    have h2 : d.S.sigma i.val / (1 - d.epsS) / (d.S.sigma (j + 1) * Real.sin s) ≤ 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have hk' := (div_le_iff₀ (mul_pos hσJ hsin)).1 hkey
      nlinarith
    calc 2⁻¹ * d.cB.conf.omegaK * (d.S.sigma i.val / (1 - d.epsS)) /
          (d.S.sigma (j + 1) * Real.sin (BoxesGeneric.tiltScaleAt d.pd (j + 1)))
        = 2⁻¹ * d.cB.conf.omegaK *
            (d.S.sigma i.val / (1 - d.epsS) / (d.S.sigma (j + 1) * Real.sin s)) := by ring
      _ ≤ 2⁻¹ * d.cB.conf.omegaK * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = d.cB.conf.omegaK := by ring
  have hmassT :
      ((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1 + 1),
          if k.val + 1 < (Fin.last (j + 1)).val + 1 then
            BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) k else 0) *
        ((BoxesGeneric.setupAt d.pd (j + 1)).inp.blendLen /
          (BoxesGeneric.setupAt d.pd (j + 1)).inp.Gam) ≤ d.cB.conf.omegaK / Real.sin s := by
    refine (rbc_frameMass_le d j hj hst (Fin.last (j + 1))).trans ?_
    rw [Fin.val_last, ← hsdef]
    rw [show 2⁻¹ * d.cB.conf.omegaK * (d.S.sigma (j + 1) / (1 - d.epsS)) /
        (d.S.sigma (j + 1) * Real.sin s) = d.cB.conf.omegaK / Real.sin s * (2⁻¹ / (1 - d.epsS)) by
      field_simp]
    have : 2⁻¹ / (1 - d.epsS) ≤ 1 := by rw [div_le_one h1ε]; linarith
    exact (mul_le_mul_of_nonneg_left this (div_nonneg homK0 hsin.le)).trans (by rw [mul_one])
  have hmono : ∀ {M ω : ℝ}, M ≤ ω → q * (1 + 2 * q ^ 2 * M) + q ≤ q * (1 + 2 * q ^ 2 * ω) + q :=
    fun h ↦ by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
        (by positivity : (0 : ℝ) ≤ 2 * q ^ 2)) hq0
      linarith
  have hFpos : ∀ i : Fin (j + 1 + 1), 0 ≤ rbcFrameFactor d.cB d.pd j i :=
    rbc_frameFactor_nonneg d j hj hst
  have hFB : ∀ i : Fin (j + 1 + 1), i.val < j + 1 →
      rbcFrameFactor d.cB d.pd j i ≤ BoxesGeneric.frameFactor d.W := by
    intro i hi
    have hm := hmassB i hi
    have h1 : rbcFrameFactor d.cB d.pd j i ≤ q * (1 + 2 * q ^ 2 * d.cB.conf.omegaK) + q := by
      unfold rbcFrameFactor
      rw [← hqdef]
      exact hmono hm
    clear hm
    have hC0 : 0 ≤ max d.W.CW d.W.CWall := le_trans zero_le_one hCbar1
    have hq3 := mul_nonneg (pow_nonneg hq0 3) hC0
    calc rbcFrameFactor d.cB d.pd j i ≤ q * (1 + 2 * q ^ 2 * d.cB.conf.omegaK) + q := h1
      _ = 2 * q + 4 * (q ^ 3 * max d.W.CW d.W.CWall) := by rw [homK]; ring
      _ ≤ 2 * q + 16 * (q ^ 3 * max d.W.CW d.W.CWall) := by linarith only [hq3]
      _ = BoxesGeneric.frameFactor d.W := by rw [hFF]; ring
  have hFT : rbcFrameFactor d.cB d.pd j (Fin.last (j + 1)) * s ≤
      BoxesGeneric.frameFactor d.W := by
    have hm := hmassT
    have h1 : rbcFrameFactor d.cB d.pd j (Fin.last (j + 1)) ≤
        q * (1 + 2 * q ^ 2 * (d.cB.conf.omegaK / Real.sin s)) + q := by
      unfold rbcFrameFactor
      rw [← hqdef]
      exact hmono hm
    clear hm
    have h2 : d.cB.conf.omegaK / Real.sin s * s ≤ 4 / 3 * d.cB.conf.omegaK := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hsin]
      nlinarith
    have h3 : (q * (1 + 2 * q ^ 2 * (d.cB.conf.omegaK / Real.sin s)) + q) * s ≤
        2 * q * s + 2 * q ^ 3 * (4 / 3 * d.cB.conf.omegaK) := by grind
    have hs2 : s ≤ 1 / 2 := hsε.trans hεh
    calc rbcFrameFactor d.cB d.pd j (Fin.last (j + 1)) * s
        ≤ (q * (1 + 2 * q ^ 2 * (d.cB.conf.omegaK / Real.sin s)) + q) * s :=
          mul_le_mul_of_nonneg_right h1 hs0.le
      _ ≤ 2 * q * s + 2 * q ^ 3 * (4 / 3 * d.cB.conf.omegaK) := h3
      _ ≤ BoxesGeneric.frameFactor d.W := by
          rw [hFF, homK]
          have hC0 : 0 ≤ max d.W.CW d.W.CWall := le_trans zero_le_one hCbar1
          have e1 : q * (2 + 16 * q ^ 2 * max d.W.CW d.W.CWall) =
              2 * q + 16 * (q ^ 3 * max d.W.CW d.W.CWall) := by ring
          have e2 : 2 * q * s + 2 * q ^ 3 * (4 / 3 * (2 * max d.W.CW d.W.CWall)) =
              2 * q * s + 16 / 3 * (q ^ 3 * max d.W.CW d.W.CWall) := by ring
          rw [e1, e2]
          have := mul_nonneg (pow_nonneg hq0 3) hC0
          nlinarith [mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ 2 * q)]
  clear hmassT
  have hR := rbc_topFrameR_le d j hj hst
  have hFF1 : 1 ≤ BoxesGeneric.frameFactor d.W := by nlinarith [pow_nonneg hq0 3]
  have hFF0 : 0 ≤ BoxesGeneric.frameFactor d.W := le_trans zero_le_one hFF1
  have hEK : d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) * BoxesGeneric.frameFactor d.W ≤
      BoxesGeneric.frameKOf d.W := by
    refine le_trans ?_ hFK1
    have hA : 0 ≤ d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) := by positivity
    have h1 : d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) * BoxesGeneric.frameFactor d.W ≤
        d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) * BoxesGeneric.frameFactor d.W ^ 2 := by
      rw [sq]; nlinarith [mul_nonneg hA hFF0]
    refine h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hCW0, hCS0]) (sq_nonneg _))
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hsi := htilt1 i.val (by omega)
    rw [hfK, le_div_iff₀ hsi.1]
    have hF := hFB i hi
    change (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd (j + 1)).normCap i *
        rbcFrameFactor d.cB d.pd j i * BoxesGeneric.tiltScaleAt d.pd i ≤
      BoxesGeneric.frameKOf d.W
    by_cases h0 : i.val = 0
    · have hN : (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd (j + 1)).normCap i =
          Real.exp (BoxesGeneric.normCapG d.W) := by
        change (if i.val = 0 then d.cG.cap.normCapOne else d.cG.cap.normCapCoef /
          Readout.tiltS d.pd i.val) = _
        rw [ite_eq_left h0, hcG]; rfl
      rw [hN]
      calc Real.exp (BoxesGeneric.normCapG d.W) * rbcFrameFactor d.cB d.pd j i *
            BoxesGeneric.tiltScaleAt d.pd i
          ≤ Real.exp (BoxesGeneric.normCapG d.W) * BoxesGeneric.frameFactor d.W * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le) hsi.2 hsi.1.le
              (by positivity)
        _ ≤ d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) * BoxesGeneric.frameFactor d.W := by
            rw [mul_one]; nlinarith [mul_nonneg (Real.exp_pos (BoxesGeneric.normCapG d.W)).le hFF0]
        _ ≤ BoxesGeneric.frameKOf d.W := hEK
    · have hN : (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd (j + 1)).normCap i =
          d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) / BoxesGeneric.tiltScaleAt d.pd i := by
        change (if i.val = 0 then d.cG.cap.normCapOne else d.cG.cap.normCapCoef /
          Readout.tiltS d.pd i.val) = _
        rw [ite_eq_right h0, hcG]; rfl
      rw [hN, div_mul_eq_mul_div, div_mul_cancel₀ _ hsi.1.ne']
      exact (mul_le_mul_of_nonneg_left hF (by positivity)).trans hEK
  · rw [hfK, show BoxesGeneric.tiltScaleAt d.pd (Fin.last (j + 1)) = s by rw [hsdef, Fin.val_last],
      le_div_iff₀ hs0, mul_assoc]
    calc RecoverBCompactTopFrameAux.rbcATopFrameR d *
          (rbcFrameFactor d.cB d.pd j (Fin.last (j + 1)) * s)
        ≤ (4 + 16 * d.W.CW * d.W.CS) * BoxesGeneric.frameFactor d.W :=
          mul_le_mul hR hFT (mul_nonneg (hFpos _) hs0.le) (by positivity)
      _ ≤ BoxesGeneric.frameKOf d.W := by
          refine le_trans ?_ hFK1
          have hA : 0 ≤ d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) := by positivity
          have h18 : 18 ≤ BoxesGeneric.frameFactor d.W := by
            rw [hFF]
            have e1 : q * (2 + 16 * q ^ 2 * max d.W.CW d.W.CWall) =
                2 * q + 16 * (q ^ 3 * max d.W.CW d.W.CWall) := by ring
            rw [e1]
            have hq3 : 1 ≤ q ^ 3 * max d.W.CW d.W.CWall :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) hCbar1
            linarith only [hq1, hq3]
          have hX0 : 0 ≤ d.W.CW * d.W.CS := mul_nonneg hCW0.le hCS0.le
          have step1 : 4 + 16 * d.W.CW * d.W.CS ≤
              (3 + 8 * d.W.CW * d.W.CS) * BoxesGeneric.frameFactor d.W := by
            have := mul_le_mul_of_nonneg_left h18 (by linarith : (0 : ℝ) ≤ 3 + 8 * d.W.CW * d.W.CS)
            linarith only [this, hX0]
          have step2 : (4 + 16 * d.W.CW * d.W.CS) * BoxesGeneric.frameFactor d.W ≤
              (3 + 8 * d.W.CW * d.W.CS) * BoxesGeneric.frameFactor d.W ^ 2 := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right step1 hFF0
          refine step2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          linarith only [hA]

/-- In standing, the geometric letters complete to the full geometric budget. -/
private theorem rbc_geomBudget_of (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d)
    (hL : RbcGeomLetters d.cB d.pd j (rbcLo d (j + 1)) (rbcHi d (j + 1))) :
    RbcGeomBudget d.cG d.cB d.pd j (rbcLo d (j + 1)) (rbcHi d (j + 1)) := by
  have hcB := hst.hcBeq
  have hcG := hst.hcGeq
  have hW := hst.hW
  have hsc : BoxesGeneric.ScalesPos d.pd (j + 1) := hj ▸ hst.boxFacts.scales
  refine ⟨⟨?_, ?_, hL.tilt_lt, hL.top_lt⟩, ?_, ?_, ?_, ?_, hL.len, hL.z2⟩
  · rw [hcB]; change 0 ≤ d.W.cvth / 2; linarith [hW.cvth_pos]
  · exact fun l hl ↦ (hsc.tilt l hl).le
  · rw [hcG]; change (0 : ℝ) < 1 / 4; norm_num
  · exact (rbc_conf_values d hst).1.le
  · rw [hcB]; change 0 ≤ 2 * d.W.Cvth; linarith [hW.Cvth_gt]
  · intro i
    unfold rbcLo
    split_ifs with hi
    · exact mul_pos hst.cpos.lenLo_pos (Real.exp_pos _)
    · rw [hcG]
      change 0 < 1 - d.L.kGrowthDrift * d.epsS
      have h1 := hst.hsmall.blend_chi1
      have h2 : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hst.hεs).le
      nlinarith

open AffineCore.Skeleton.StageAux.RecoverBCompactAux in
/-- Membership in the blend's compact set from the three budgets: with anchors at `t_a`, recovered
growth, and a blend solution in the assumed bands, every state of the blend lies in `blendC`. -/
theorem rbc_pack (d : LeafData) (j : ℕ) (hj : d.j = j + 1) (hst : GenStanding d)
    (hA : RbcAmpBudget d.cB d.pd j) {lo hi : Fin (j + 1 + 1) → ℝ}
    (hG : RbcGeomBudget d.cG d.cB d.pd j lo hi) (hF : RbcFrameLetters d j) :
    let pd := d.pd
    let Sset := Readout.stageSetup pd (j + 1)
    (∀ i : Fin (j + 1 + 1),
      lo i ≤ ‖Readings.zeta Sset.P (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) i‖ ∧
        ‖Readings.zeta Sset.P (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) i‖ ≤ hi i) →
    (∀ t ∈ Icc Sset.tin Sset.thor,
      (Boxes.ofList (BoxesGrowth.growthList d.cG pd (j + 1))
        (BoxesGrowth.growthC d.cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        (Boxes.ofList (BoxesGeneric.blendList d.cB pd (j + 1))
          (BoxesGeneric.blendC d.cB pd (j + 1))).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, x t ∈ BoxesGeneric.blendC d.cB pd (j + 1) := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  cases hj
  intro pd Sset hanch hGr hGsol _ c hc x hx hx0 hass t ht
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hconf : x (Sset.ta pd.pr pd.th) ∈ BoxesGrowth.confining cG.box Sset.P
      (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) := by
    rw [hx0]; exact (hGr _ hta).1
  have hth := hst.thNonneg
  have hwin : ∀ s ∈ Icc (Sset.ta pd.pr pd.th) c,
      s - Sset.ta pd.pr pd.th ≤ Sset.inp.blendLen / Sset.inp.Gam := by
    intro s hs
    have h1 : c ≤ Sset.t1 pd.pr pd.th := hc.2
    have h2 : Sset.t1 pd.pr pd.th = Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam := rfl
    linarith [hs.2]
  have hramp_eta : ∀ y : ℝ, 0 ≤ pd.pr.eta y ∧ pd.pr.eta y ≤ 1 :=
    fun y ↦ RecoverGParentCore.eta_mem_unit hst.hP y
  have hramp : ∀ (s : ℝ) (l : Fin (j + 1 + 1)), 0 ≤ Readings.ramp pd.pr.eta Sset.P s l ∧
      Readings.ramp pd.pr.eta Sset.P s l ≤ 1 :=
    fun s l ↦ hramp_eta _
  have hsc : BoxesGeneric.ScalesPos pd (j + 1) := hst.boxFacts.scales
  have hdrift := rbc_drift_all hG.chart hth.len hth.det (c := cB) hx hass hx0
    hwin hconf hramp hG.vthOldHiA_nonneg (fun l hl ↦ (hsc.sig l (by omega)).le)
  have hanch' : ∀ i : Fin (j + 1 + 1), lo i ≤ ‖Readings.zeta Sset.P (x (Sset.ta pd.pr pd.th)) i‖ ∧
      ‖Readings.zeta Sset.P (x (Sset.ta pd.pr pd.th)) i‖ ≤ hi i := by rw [hx0]; exact hanch
  have hgeo := rbc_geometry (Nat.succ_pos j) hG.chart hth.len hth.det (c := cB) hc.1 hx hass
    hconf hG.lo_pos hanch' hdrift hG.lenLo_nonneg hG.len hG.z2
  have hamp := fun s hs ↦ rbc_amp_clauses hA hsc hst.initBS.b_target_pos (hass s hs)
    (fun i ↦ (hgeo s hs i).2.1.1)
  have hlen0 : 0 < cB.conf.lenLo := (rbc_conf_values _ hst).1
  have hz20 : 0 < cB.conf.z2Lo := lt_of_lt_of_le (by norm_num) (rbc_conf_values _ hst).2.2.2.1
  have heta : Continuous pd.pr.eta := hst.hP.eta_smooth.continuous
  have hframe_of : ∀ i : Fin (j + 1 + 1), ∀ R₀ : ℝ, ‖(x (Sset.ta pd.pr pd.th)).M i‖ ≤ R₀ →
      R₀ * rbcFrameFactor cB pd j i ≤ cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i →
      ‖(x t).M i‖ ≤ cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i :=
    fun i R₀ h0 hbud ↦ RecoverBCompactFrameAux.rbc_frame_item_cap heta hramp_eta hx i
      (fun s hs ↦ (hgeo s hs i).1) (fun s hs k ↦ hz20.trans_le (hgeo s hs k).2.2) hlen0
      (fun s hs ↦ (hgeo s hs i).2.1) (fun k ↦ BoxesGeneric.omegaCap cB.conf pd (j + 1) k)
      (fun s hs k _ ↦ ((hamp s hs).2 k).2) h0 hwin hbud t ht
  have hchi : 0 < cG.box.chiLoR := by
    have hcGv : cG = _ := hst.hcGeq
    rw [hcGv]
    change 0 < 1 - L.kGrowthDrift * epsS
    have h1 := hst.hsmall.blend_chi1
    have h2 : 0 ≤ L.kBlendDrift * epsS := (mul_pos hst.hL.kBlendDrift_pos hst.hεs).le
    nlinarith
  have htopR : ‖(x (Sset.ta pd.pr pd.th)).M (Fin.last (j + 1))‖
      ≤ RecoverBCompactTopFrameAux.rbcATopFrameR
          ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩ := by
    rw [hx0]
    exact RecoverBCompactTopFrameAux.rbc_a_topFrame_anchor _ hst hchi hta
      (hGsol.mono le_rfl hta.2) ODE.flow_self (fun s hs ↦ hGr s ⟨hs.1, hs.2.trans hta.2⟩)
      ⟨hta.1, le_rfl⟩
  have hframe : ∀ i : Fin (j + 1 + 1),
      ‖(x t).M i‖ ≤ cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i := by
    intro i
    by_cases hi : i.val < j + 1
    · exact hframe_of i _ (rbc_anchor_of_confining hconf i).2.1 (hF.below i hi)
    · have : i = Fin.last (j + 1) := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst this
      exact hframe_of _ _ htopR hF.top
  exact rbc_mem_confine (rbc_conf_values _ hst).2.2.2.1 (hamp t ht).1 (fun i ↦
    ⟨(hgeo t ht i).1, hframe i, ((hamp t ht).2 i).1,
    ((hamp t ht).2 i).2, (hgeo t ht i).2.1.1, (hgeo t ht i).2.1.2, (hgeo t ht i).2.2⟩)

/-- The leaf `BlendCompactStatement` from a packing statement for every datum in
standing. -/
private theorem rbc_rootOf
    (hpack : ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
      let pd := d.pd
      let Sset := Readout.stageSetup pd (j + 1)
      (∀ t ∈ Icc Sset.tin Sset.thor,
        (Boxes.ofList (BoxesGrowth.growthList d.cG pd (j + 1))
          (BoxesGrowth.growthC d.cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
      ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
        (Sset.virtualGrowth pd.pr pd.th) →
      Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
      ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
        ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
        x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
        (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
          (Boxes.ofList (BoxesGeneric.blendList d.cB pd (j + 1))
            (BoxesGeneric.blendC d.cB pd (j + 1))).InAssumed (x t)) →
        ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, x t ∈ BoxesGeneric.blendC d.cB pd (j + 1)) :
    BlendCompactStatement := by
  intro d hst
  obtain ⟨j, hj⟩ : ∃ j : ℕ, d.j = j + 1 := ⟨d.j - 1, (Nat.succ_pred_eq_of_pos hst.one_le).symm⟩
  have h := hpack d j hj hst
  revert h
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  cases hj
  intro h
  exact h

/-- The compact-set leaf `BlendCompactStatement`, from the amplitude letters, the geometric
letters and the chart budget at every datum in standing. -/
theorem rbc_root
    (hBud : ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
      RbcAmpLetters d.cB d.pd j ∧
        RbcGeomLetters d.cB d.pd j (rbcLo d (j + 1)) (rbcHi d (j + 1)) ∧
        RecoverGParent.ChartBudget d) :
    BlendCompactStatement := by
  refine rbc_rootOf (fun d j hj hst hG hGsol hhit c hc x hx hx0 hass ↦ ?_)
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  cases hj
  obtain ⟨hL, hGm, hcb⟩ := hBud _ j rfl hst
  have hanch := rbc_anchors_of _ hst hcb
  exact rbc_pack _ j rfl hst (rbc_ampBudget_of _ j rfl hst hL) (rbc_geomBudget_of _ j rfl hst hGm)
    (rbc_frameLetters_of _ j rfl hst) (hanch hG hGsol) hG hGsol hhit c hc x hx hx0 hass

/-- The frame leaf `RbcFrameRec`, from the same three budgets. -/
theorem rbc_frameClause
    (hBud : ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
      RbcAmpLetters d.cB d.pd j ∧
        RbcGeomLetters d.cB d.pd j (rbcLo d (j + 1)) (rbcHi d (j + 1)) ∧
        RecoverGParent.ChartBudget d) :
    RbcFrameRec := by
  intro d j hj hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  cases hj
  intro pd Sset hG hGsol hhit c hc x hx hx0 hass t ht i
  obtain ⟨hL, hGm, hcb⟩ := hBud _ j rfl hst
  have hanch := rbc_anchors_of _ hst hcb
  have hmem := rbc_pack _ j rfl hst (rbc_ampBudget_of _ j rfl hst hL)
    (rbc_geomBudget_of _ j rfl hst hGm) (rbc_frameLetters_of _ j rfl hst) (hanch hG hGsol) hG hGsol
    hhit c hc x hx hx0 hass t ht
  exact (hmem.2 i).2.1

end AffineCore.Construction.StageAnalysis.RecoverBCompactRootAux
