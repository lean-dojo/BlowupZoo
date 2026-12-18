/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.LandingSigns
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Design.Statement.Protocol.CurveReadout
public import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Framework.StageAux.PsidotWindow

/-!
# Upper recovery of the carried blend boxes

We prove `BlendOlderLayersUpperStatement`, the stage-schema leaf for the upper edges of all blend
boxes from index 10 on, the carried boxes of the older layers (their vorticities `Ω_i`, gradient
ratios `Aamp_i / σ_i^2` and relative tilts). A blend run in the assumed bands is glued to the growth
run before `t_a`, read off as a skeleton readout, and the recovery of the older layers in Lemma
4.13(d), `OlderLayersDriftAlongStatement`, gives the recovered bands, which the letters of the blend
boxes contain.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendOlderLayersUpperStatement

open AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Protocol.StageSetup
  AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.BoxesGrowth

open Leaves.SteerOlderLayersUpperStatement
    (C3BoxItems c3_boxItems_of_coords c3_boxItems_of_growthRecovered)

/-- Every blend box from index 10 on is one of the carried boxes `carriedSegments`. -/
private theorem c3_get_mem_carried (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) {n : ℕ}
    (hn : n < (blendList c pd j).length) (h10 : 10 ≤ n) :
    (blendList c pd j).get ⟨n, hn⟩ ∈ carriedSegments c.carried pd j := by
  rw [List.get_eq_getElem]
  unfold blendList
  rw [List.getElem_append_right (by simpa using h10)]
  exact List.getElem_mem _

/-- Gluing a growth solution up to `t_a` to a blend solution after it gives a solution of the stage
field from the planted state that agrees with the blend solution on `[t_a, c]`. -/
private theorem c3_glued_solvesOn_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) {y x : ℝ → StageState (m + 1)} {c : ℝ}
    (hta : S.tin ≤ S.ta pr th)
    (hy : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th) y)
    (hy0 : y S.tin = S.x0)
    (hc : c ∈ Icc (S.ta pr th) (S.t1 pr th))
    (hx : ODE.SolvesOn (S.preField pr th) (S.U th) (S.ta pr th) c x)
    (hxa : x (S.ta pr th) = y (S.ta pr th)) (l : ℝ) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin c (fun t ↦
      if t ≤ S.ta pr th then y t else x t) ∧
      (fun t ↦ if t ≤ S.ta pr th then y t else x t) S.tin = S.x0 ∧
      EqOn (fun t ↦ if t ≤ S.ta pr th then y t else x t) x (Icc (S.ta pr th) c) := by
  have hy' : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.ta pr th) y :=
    hy.congr_field fun t ht ↦ (agree_growth_of H l t (y t) ht.2.le).symm
  have hx' : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.ta pr th) c x :=
    hx.congr_field fun t ht ↦ (agree_free_of H l t (x t) (ht.2.le.trans hc.2)).symm
  have hcont : ContinuousOn (fun p : ℝ × StageState (m + 1) ↦ S.fieldAt pr th l p.1 p.2)
      (Icc S.tin c ×ˢ S.U th) :=
    (smooth_fieldAt H l).continuousOn.mono (Set.prod_mono (subset_univ _) le_rfl)
  refine ⟨ODE.SolvesOn.append hy' hx' hta hc.1 hxa.symm hcont, ?_, ?_⟩
  · change (if S.tin ≤ S.ta pr th then y S.tin else x S.tin) = S.x0
    rw [ite_eq_left hta, hy0]
  · intro t ht
    change (if t ≤ S.ta pr th then y t else x t) = x t
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [ite_eq_left h.symm.le, ← h, hxa]
    · rw [ite_eq_right (not_le.2 h)]

/-- Glues the virtual growth path of stage `j` of the protocol before `t_a` to a pre-steer solution
`x` on `[t_a, c]` that starts at the hit state. At every kick `l` the glued path solves `fieldAt l`
on `[tin, c]` from `x0`, equals `x` on `[t_a, c]` and equals the growth path on `[tin, t_a]`. -/
private theorem c3_blendCurve_solvesOn_fieldAt (W : StageWindows) {P : DesignParams}
    (hP : P.Admissible) {N1 : ℝ} (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (j : ℕ)
    (hΓ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam)
    (hΛ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Lam)
    (hbl : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.blendLen)
    (htil : (Readout.stageSetup (protocolData W.CS P N1 k) j).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) j).thor)
    (hGsol : ODE.SolvesOn (StageField.growthField (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) j).P)
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th)
      (Readout.stageSetup (protocolData W.CS P N1 k) j).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) j).thor
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).virtualGrowth (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th))
    {c : ℝ}
    (hc : c ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th))
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((Readout.stageSetup (protocolData W.CS P N1 k) j).preField
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) c x)
    (hxa : x ((Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      (Readout.stageSetup (protocolData W.CS P N1 k) j).virtualGrowth (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th))
    (l : ℝ) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd j
    let y : ℝ → StageState (j + 1) :=
      fun t ↦ if t ≤ Sset.ta pd.pr pd.th then Sset.virtualGrowth pd.pr pd.th t else x t
    ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) Sset.tin c y ∧ y Sset.tin = Sset.x0 ∧
      EqOn y x (Icc (Sset.ta pd.pr pd.th) c) ∧
      EqOn y (Sset.virtualGrowth pd.pr pd.th) (Icc Sset.tin (Sset.ta pd.pr pd.th)) := by
  intro pd Sset y
  have hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0 := fun j _ ↦
    (Skeleton.StageAux.LandingSigns.signs_N_pos hP hN1 j).ne'
  have H : RegularInputs pd.pr pd.th Sset :=
    Skeleton.StageAux.ReadoutAlong.regularInputs_protocolData W hP N1 k j hN hΓ.le hΛ.le
      (div_nonneg hbl hΓ.le)
  have hta_mem : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hy := hGsol.mono le_rfl hta_mem.2
  have hy0 : Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 := ODE.flow_self
  obtain ⟨h1, h2, h3⟩ := c3_glued_solvesOn_fieldAt H hta_mem.1 hy hy0 hc hx hxa l
  refine ⟨h1, h2, h3, fun t ht ↦ ?_⟩
  change (if t ≤ Sset.ta pd.pr pd.th then Sset.virtualGrowth pd.pr pd.th t else x t) = _
  rw [ite_eq_left ht.2]

open AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The gradient amplitude of the readout of a curve equals the amplitude of the curve's state, for
a layer whose frequency is the scheduled `N`. -/
private theorem c3_readoff_Aamp (fr : CurveFrame) {m : ℕ} (Pl : Planting (m + 1))
    (x : ℝ → StageState (m + 1))
    (P : DesignParams) (N1 : ℝ) (i : Fin (m + 1)) (hN : Pl.Nlay i = N P N1 (i.val + 1)) (t : ℝ) :
    (readoutOfCurve fr Pl x).Aamp P N1 (i.val + 1) t = Readings.Aamp Pl (x t) i := by
  unfold SkeletonReadout.Aamp SkeletonReadout.Pamp Readings.Aamp Readings.Pamp
  rw [ite_eq_right (Nat.succ_ne_zero _), readoutOfCurve_zeta, readoutOfCurve_Theta, hN]

/-- Under `SmallEnough` with `εs ≥ 0`, the lower recovered edges of the carried blend boxes built
from the letters lie below the lower bands of Lemma 4.13(d): `omOldLoR ≤ 1/3 - kOmegaLand εs`,
`vthOldLoR ≤ 2/3 - kVarthetaFloor εs` and `1 - aOldTolR ≤ 1 - kAmpHold εs`. -/
private theorem c3_lower_letters {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {eps epsS : ℝ} (hL : L.Valid)
    (hsmall : StageAnalysis.SmallEnough W L P eps epsS) (hεs : 0 ≤ epsS) :
    (BlendBoxConsts.ofLetters W L eps epsS).carried.omOldLoR ≤ 1 / 3 - L.kOmegaLand * epsS ∧
      (BlendBoxConsts.ofLetters W L eps epsS).carried.vthOldLoR ≤ 2 / 3 - L.kVarthetaFloor * epsS ∧
      1 - (BlendBoxConsts.ofLetters W L eps epsS).carried.aOldTolR ≤ 1 - L.kAmpHold * epsS := by
  refine ⟨?_, ?_, ?_⟩
  · change W.cW ≤ _
    have h := hsmall.omega_window.1
    have hm : (L.kOmegaLand + L.kOmegaIncr) * epsS ≤
        max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * epsS :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεs
    nlinarith [hL.kOmegaIncr_pos]
  · change W.cvth ≤ _
    have h := hsmall.vartheta_window.1
    have hm : L.kVarthetaFloor * epsS ≤ max L.kVarthetaFloor L.kVarthetaLand * epsS :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hεs
    linarith
  · change 1 - eps ≤ _
    linarith [hsmall.ampHold_eps]

/-- Under `SmallEnough` the upper recovered edge of the carried gradient ratio covers
`1 + kAmpHold εs`. -/
private theorem c3_upper_letters_A {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {eps epsS : ℝ} (hsmall : StageAnalysis.SmallEnough W L P eps epsS) :
    1 + L.kAmpHold * epsS ≤ 1 + (BlendBoxConsts.ofLetters W L eps epsS).carried.aOldTolR := by
  change _ ≤ 1 + eps
  linarith [hsmall.ampHold_eps]

/-- Under generic standing `blendScale · s_j ≤ (c_ϑ/4) s_{j-1}`, where `s_i = tiltScaleAt pd i` is
the tilt scale of layer `i`. It is the cap on the previous tilt that `c3_boxItems_of_blendAssumed`
needs. -/
private theorem c3_cap_blend (d : LeafData) (hst : GenStanding d) :
    StageAnalysis.blendScale d.W * tiltScaleAt d.pd d.j ≤ d.W.cvth / 4 * tiltScaleAt d.pd
        (d.j - 1) := by
  have hj := hst.one_le
  have hCphi : 0 < d.W.Cphi := by
    have h1 := hst.hPW.Cphi_gt; have h2 := hst.hP.cLam_pos; have h3 := hst.hP.one_le_H2
    nlinarith
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hcv : 0 < d.W.cvth := hst.hW.cvth_pos
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have hot := hst.hsmall.oldTilt_neg
  have hε8 : 8 * d.epsS ≤ d.W.cvth := by nlinarith
  have htail := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt_tail d hst d.j (d.j + 1) hj
      (by omega) le_rfl
  rw [Nat.Ioc_succ_singleton, Finset.sum_singleton] at htail
  have es1 : tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    unfold LeafData.S LeafData.pd;
        exact (Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j).symm
  have es0 : tiltScaleAt d.pd (d.j - 1) = d.S.sTilt d.P d.N1 d.k d.j := by
    unfold LeafData.S LeafData.pd
    have := (Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k (d.j - 1)).symm
    rwa [show d.j - 1 + 1 = d.j by omega] at this
  rw [es1, es0]
  have hs0 : 0 ≤ d.S.sTilt d.P d.N1 d.k d.j := by
    rcases Nat.lt_or_ge d.j 2 with h | h
    · have : d.j = 1 := by omega
      rw [this, ← show tiltScaleAt d.pd 0 = d.S.sTilt d.P d.N1 d.k 1 from by rfl]
      exact (hst.boxFacts.scales.tilt 0 (by omega)).le
    · exact (Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst d.j h (by omega)).1.le
  unfold StageAnalysis.blendScale
  have h16 : 0 < 16 * d.W.Cvth := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h16]
  have h1 : d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ d.W.cvth / 8 * d.S.sTilt d.P d.N1 d.k d.j :=
    htail.trans (mul_le_mul_of_nonneg_right (by linarith) hs0)
  have h2 : d.W.cvth / 8 * d.S.sTilt d.P d.N1 d.k d.j ≤ d.W.cvth / 4 * d.S.sTilt d.P d.N1 d.k d.j *
      (16 * d.W.Cvth) := by
    have : 0 ≤ d.W.cvth * d.S.sTilt d.P d.N1 d.k d.j := mul_nonneg hcv.le hs0
    nlinarith
  exact h1.trans h2

/-- A state in the assumed blend bands gives the box items `C3BoxItems` of its readout: the older
vorticities in `[c_W σ/2, 2 C_W σ]`, the gradient ratios within `2ε` of `1`, the relative tilts in
`[c_ϑ s/2, 2 C_ϑ s]` and a small previous tilt. -/
private theorem c3_boxItems_of_blendAssumed (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hcap : 2 ≤ n → blendScale W * tiltScaleAt (protocolData W.CS P N1 k) n ≤
      W.cvth / 4 * tiltScaleAt (protocolData W.CS P N1 k) (n - 1))
    (X : ℝ → StageState (n + 1)) (t : ℝ)
    (hIn : (blendBoxes (BlendBoxConsts.ofLetters W L eps epsS)
      (protocolData W.CS P N1 k) n).InAssumed (X t)) :
    C3BoxItems W P eps N1 k
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P X) n t := by
  set pd := protocolData W.CS P N1 k
  set cB := BlendBoxConsts.ofLetters W L eps epsS
  set Pl := (Readout.stageSetup pd n).P
  have bphiP := bound_of_inAssumed_blend hIn (spec_phiPrevB_mem cB pd n)
  change -(blendScale W * tiltScaleAt pd n) ≤ tiltIdx Pl (X t) (BoxesGeneric.prevIdx n) ∧
    tiltIdx Pl (X t) (BoxesGeneric.prevIdx n) ≤ blendScale W * tiltScaleAt pd n at bphiP
  refine c3_boxItems_of_coords W P eps N1 k n hn X t (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (fun h2 ↦ (abs_le.2 ⟨bphiP.1, bphiP.2⟩).trans (hcap h2))
  · have bOm := bound_of_inAssumed_blend hIn (spec_OmegaOld_mem_blend cB pd n ⟨i, by omega⟩)
    have bA := bound_of_inAssumed_blend hIn (spec_AratioOld_mem_blend cB pd n ⟨i, by omega⟩)
    change W.cW / 2 * sigAt pd i ≤ (X t).Omega ⟨i, _⟩ ∧ (X t).Omega ⟨i, _⟩ ≤
        2 * W.CW * sigAt pd i at bOm
    change 1 - 2 * eps ≤ Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ∧
      Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ≤ 1 + 2 * eps at bA
    exact ⟨by linarith [bOm.1], bOm.2, bA.1, bA.2⟩
  · have bV := bound_of_inAssumed_blend hIn (spec_varthetaAll_mem_blend cB pd n ⟨i, by omega⟩)
    change W.cvth / 2 * tiltScaleAt pd i ≤ varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ∧
      varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ≤ 2 * W.Cvth * tiltScaleAt pd i at bV
    have hcast : (Fin.castSucc (⟨i, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨i, by omega⟩ := rfl
    rw [hcast] at bV
    exact ⟨by linarith [bV.1], bV.2⟩

/-- Time spans of the blend phase: from the stage start to any `c ≤ t₁` the elapsed time is at
  most `2 C_S / σ_j`, and from the end `t_B` of each older steer to any `t ≤ c` it is at most
  `C_T / σ_q`. -/
private theorem blend_time_spans (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    let S := Protocol.readout W P N1 k
    ∀ cc ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ t ∈ Icc (Sset.ta pd.pr pd.th) cc,
      cc - S.tIn (j + 1 + 1) ≤ 2 * (W.CS / S.sigma (j + 1 + 1 - 2)) ∧
      ∀ q : ℕ, 1 ≤ q → q + 1 ≤ j + 1 → t - S.tB (q + 1) ≤ W.CT / S.sigma q := by
  intro pd Sset S cc hcc t ht
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam' : 0 < Sset.inp.Gam := by
    have := hst.sched.Gam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hLam' : 0 < Sset.inp.Lam := by
    have := hst.sched.Lam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Lam_succ] at this
  set ta : ℝ := Sset.ta pd.pr pd.th
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have htIn : S.tIn (j + 1 + 1) = Sset.tin := Bridge.readout_tIn_succ W P N1 k (j + 1)
  have hhor : 2 * Sset.inp.horizon ≤ 2 * (W.CS / S.sigma j) := by
    have h := Leaves.SteerOlderLayersUpperStatement.v9t_sched_elapsed_two ⟨W, L, P, eps, epsS, dev,
        N1, k, C, cG, cB, cS, K, k1, j + 1⟩ hst (j + 1 + 1) (by omega) le_rfl
    dsimp only [LeafData.S, LeafData.pd] at h
    rw [sub_self, zero_add, show j + 1 + 1 - 2 = j by omega] at h
    have hCT : W.CT = 2 * W.CS := rfl
    rw [hCT, mul_div_assoc] at h
    exact h
  have hlenC : cc - ta ≤ 1 / Sset.inp.Gam := by
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith [hcc.2]
  have hinvGam' : 1 / Sset.inp.Gam ≤ Sset.inp.horizon := by
    have hwf := Leaves.SteerOlderLayersUpperStatement.v9t_sched_windows_fit
        ⟨W, L, P, eps, epsS, dev,
        N1, k, C, cG, cB, cS, K, k1, j + 1⟩ hst
    dsimp only [LeafData.pd] at hwf
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    have h4 : Sset.inp.steerLen = 1 + 1 / Sset.inp.Lam :=
      Skeleton.ReadoutDict.inputs_steerLen W P N1 k (j + 1)
    have hst0 : 0 ≤ Sset.inp.steerLen / Sset.inp.Gam := by
      rw [h4]; exact div_nonneg (by positivity) hGam'.le
    rw [h3] at hwf
    linarith [hwf.1, hwf.2]
  have hle2 : cc - S.tIn (j + 1 + 1) ≤ 2 * (W.CS / S.sigma (j + 1 + 1 - 2)) := by
    rw [htIn, show j + 1 + 1 - 2 = j by omega]
    have : Sset.thor = Sset.tin + Sset.inp.horizon := rfl
    linarith [hta_mem.2, hlenC, hinvGam', hhor]
  have hlenB : t - ta ≤ 1 / Sset.inp.Gam := by linarith [hlenC, ht.2]
  have hspanT : t - Sset.tin ≤ 2 * Sset.inp.horizon := by
    have : Sset.thor = Sset.tin + Sset.inp.horizon := rfl
    linarith [hta_mem.2, hlenB, hinvGam']
  have hspan : ∀ q : ℕ, 1 ≤ q → q + 1 ≤ j + 1 →
      t - S.tB (q + 1) ≤ W.CT / S.sigma q := by
    intro q hq1 hqj
    have htB : S.tB (q + 1) = S.tIn (q + 2) := Bridge.readout_tB_eq_tIn_succ W P N1 k q
    have hel : (S.tIn (j + 1 + 1) - S.tIn (q + 2)) + 2 * Sset.inp.horizon ≤
        W.CT / S.sigma (q + 2 - 2) :=
      Leaves.SteerOlderLayersUpperStatement.v9t_sched_elapsed_two
          ⟨W, L, P, eps, epsS, dev, N1, k, C,
        cG, cB, cS, K, k1, j + 1⟩ hst (q + 2) (by omega)
        (by change q + 2 ≤ j + 1 + 1; omega)
    rw [Nat.add_sub_cancel] at hel
    rw [htB]
    linarith [hspanT, htIn]
  exact ⟨hle2, hspan⟩

/-- The drift `R σ² s Δ` of an older vorticity over an elapsed time `Δ ≤ C_T / σ` is at most
  `K ε σ` when `0 < s ≤ ε` and `R C_T ≤ K`. -/
private theorem omega_drift_le {R s σ e Δ CT K : ℝ} (hσ : 0 < σ) (hs0 : 0 < s) (hs : s ≤ e)
    (he : 0 ≤ e) (hR0 : 0 ≤ R) (hCT : 0 ≤ CT) (hsp : Δ ≤ CT / σ) (hK : R * CT ≤ K) :
    R * σ ^ 2 * s * Δ ≤ K * e * σ := by
  have h1 : σ * Δ ≤ CT := by
    have := (le_div_iff₀ hσ).1 hsp
    linarith [mul_comm σ Δ]
  calc R * σ ^ 2 * s * Δ = R * s * σ * (σ * Δ) := by ring
    _ ≤ R * e * σ * CT := by
      have ha : R * s * σ ≤ R * e * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hR0) hσ.le
      by_cases hpos : 0 ≤ σ * Δ
      · exact mul_le_mul ha h1 hpos (mul_nonneg (mul_nonneg hR0 he) hσ.le)
      · push Not at hpos
        nlinarith [mul_nonneg (mul_nonneg hR0 hs0.le) hσ.le, mul_nonneg (mul_nonneg hR0 he) hσ.le]
    _ = (R * CT) * e * σ := by ring
    _ ≤ K * e * σ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK he) hσ.le

/-- On a pre-field curve inside the assumed blend boxes, every carried old-layer reading stays
between
  its two blend bounds. -/
theorem carriedB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hrec : OlderLayersDriftAlongStatement)
    {n : ℕ} (h10 : 10 ≤ n) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : n < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        ((blendList cB pd (j + 1)).get ⟨n, hn⟩).lo' ≤
          ((blendList cB pd (j + 1)).get ⟨n, hn⟩).f (x t) ∧
          ((blendList cB pd (j + 1)).get ⟨n, hn⟩).f (x t) ≤
            ((blendList cB pd (j + 1)).get ⟨n, hn⟩).hi' := by
  intro pd Sset hn hG hGsol hhit cc hcc x hx hx0 hA t ht
  set S : SkeletonReadout := Protocol.readout W P N1 k
  have hsig : ∀ i : ℕ, i + 1 ≤ j + 1 → 0 < sigAt pd i := hst.boxFacts.scales.sig
  have hscale0 : ∀ l : ℕ, l ≤ j + 1 → 0 < tiltScaleAt pd l := hst.boxFacts.scales.tilt
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam' : 0 < Sset.inp.Gam := by
    have := hst.sched.Gam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hLam' : 0 < Sset.inp.Lam := by
    have := hst.sched.Lam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Lam_succ] at this
  have hbl : 0 ≤ Sset.inp.blendLen := by
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3]; exact zero_le_one
  set ta : ℝ := Sset.ta pd.pr pd.th
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  obtain ⟨hysol, hy0, hEq, hEqG⟩ :=
    c3_blendCurve_solvesOn_fieldAt W hst.hP hst.hN1.le k (j + 1) hGam' hLam' hbl htil
      hGsol hcc hx hx0 0
  set y : ℝ → StageState (j + 1 + 1) :=
    fun t ↦ if t ≤ Sset.ta pd.pr pd.th then Sset.virtualGrowth pd.pr pd.th t else x t
  have htIn : S.tIn (j + 1 + 1) = Sset.tin := Bridge.readout_tIn_succ W P N1 k (j + 1)
  have hfr := StageAnalysis.OldStrainDriftStatement.c3_frame_eqs W P N1 k
  have hidx := RecoverGParent.idx_at_tIn ⟨W, L, P, eps, epsS, dev, N1, k, C, cG,
      cB, cS, K, k1, j + 1⟩ hst
  have hle := @Skeleton.StageAux.PsidotWindow.H0_tin_le_tIn ⟨W, L, P, eps, epsS, dev, N1, k, C,
      cG, cB, cS, K, k1, j + 1⟩ hst
  dsimp only [LeafData.pd] at hidx hle
  have hy0' : y (S.tIn (j + 1 + 1)) = Sset.x0 := by rw [htIn]; exact hy0
  have hagree := StageAnalysis.OldStrainDriftStatement.c3_agree_tIn W P N1 k (j + 1) hidx hle hy0'
  have hsol' : ODE.SolvesOn (Sset.fieldAt pd.pr pd.th 0) (Sset.U pd.th)
      (S.tIn (j + 1 + 1)) cc y := by
    grind
  have hH := Leaves.SteerOlderLayersUpperStatement.c3_hypH_of
      ⟨W, L, P, eps, epsS, dev, N1, k, C, cG,
      cB, cS, K, k1, j + 1⟩ hst
  have hlam : (0 : ℝ) ∈ Icc 0 (S.lamMax P N1 k (j + 1 + 1)) := by
    refine ⟨le_rfl, ?_⟩
    have := hst.sched.lamMax_pos; dsimp only [LeafData.S] at this
    exact this.le
  have hcGe' : cG = BoxesGrowth.GrowthBoxConsts.ofLetters W L P eps epsS := hst.hcGeq
  have hcBe' : cB = BlendBoxConsts.ofLetters W L eps epsS := hst.hcBeq
  have hAold : L.kAmpHold * epsS ≤ 2 * eps := by
    have h1 := hst.hsmall.ampHold_eps; have h2 := hst.hε; linarith
  have hsig0 : ∀ i : ℕ, i + 1 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦ (hsig i hi).le
  have hsc0 : ∀ i : ℕ, i ≤ j + 1 → 0 ≤ tiltScaleAt pd i := fun i hi ↦ (hscale0 i hi).le
  have hcap : 2 ≤ j + 1 → StageAnalysis.blendScale W * tiltScaleAt pd (j + 1) ≤
      W.cvth / 4 * tiltScaleAt pd (j + 1 - 1) :=
    fun _ ↦ c3_cap_blend ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩ hst
  have hBox : ∀ s ∈ Icc (S.tIn (j + 1 + 1)) cc,
      C3BoxItems W P eps N1 k (Protocol.readoutOfCurve (Protocol.frameOf P pd) Sset.P y)
        (j + 1) s := by
    intro s hs
    rw [htIn] at hs
    by_cases hsa : s ≤ ta
    · have hIn := hG s ⟨hs.1, hsa.trans hta_mem.2⟩
      rw [← hEqG ⟨hs.1, hsa⟩, hcGe'] at hIn
      exact c3_boxItems_of_growthRecovered W L P eps epsS N1 k (j + 1) (by omega) hst.hW hAold
          hsig0 hsc0 y s hIn
    · have hs' : s ∈ Icc ta cc := ⟨(not_le.1 hsa).le, hs.2⟩
      have hIn := hA s hs'
      rw [← hEq hs', hcBe'] at hIn
      exact c3_boxItems_of_blendAssumed W L P eps epsS N1 k (j + 1) (by omega) hcap y s hIn
  have hle1 : S.tIn (j + 1 + 1) ≤ cc := by rw [htIn]; exact hta_mem.1.trans hcc.1
  have hspans := blend_time_spans W L P eps epsS dev N1 k C cG cB cS K k1 j hst cc hcc
  have hle2 : cc - S.tIn (j + 1 + 1) ≤ 2 * (W.CS / S.sigma (j + 1 + 1 - 2)) := (hspans t ht).1
  have hR := hrec W L P eps epsS N1 k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε hst.hεle
    hst.hεs hst.hsmall hst.hk hst.hschedF (j + 1) 0 hlam y cc (by omega) hfr.1 hfr.2.1 hfr.2.2.1
      hfr.2.2.2.1 hfr.2.2.2.2
    hy0' hagree.1 hagree.2 hsol' hH hle1 hle2 hBox
  have htI : t ∈ Icc (S.tIn (j + 1 + 1)) cc := by rw [htIn]; exact ⟨hta_mem.1.trans ht.1, ht.2⟩
  obtain ⟨hΩc, _, hϑc, hϑ1⟩ := hR t htI
  have hyx : y t = x t := hEq ht
  have hmem := c3_get_mem_carried cB pd (j + 1) hn h10
  have hlower : ((blendList cB pd (j + 1)).get ⟨n, hn⟩).lo' ≤
      ((blendList cB pd (j + 1)).get ⟨n, hn⟩).f (x t) := by
    have hlet := c3_lower_letters (P := P) hst.hL hst.hsmall hst.hεs.le
    rw [← hcBe'] at hlet
    rcases Leaves.SteerOlderLayersUpperStatement.stC_mem_carried_cases cB.carried pd (j + 1)
        hmem with ⟨i, hb⟩ | ⟨i, hb⟩ | ⟨i, hb⟩ <;> rw [hb]
    · change cB.carried.omOldLoR * sigAt pd i ≤ (x t).Omega ⟨i.val, _⟩
      have hq := (hΩc (i.val + 1) (by omega) (by have := i.isLt; omega)).2.2.1
      rw [Bridge.readout_sigma_succ,
          Leaves.SteerOlderLayersUpperStatement.c3_R_Omega_succ _ _ _ ⟨i.val, by omega⟩, hyx] at hq
      exact le_trans (mul_le_mul_of_nonneg_right hlet.1 (hsig i (by have := i.isLt; omega)).le) hq
    · change 1 - cB.carried.aOldTolR ≤ Readings.Aamp Sset.P (x t) ⟨i.val, _⟩ / sigAt pd i ^ 2
      have hq := (hΩc (i.val + 1) (by omega) (by have := i.isLt; omega)).2.2.2.2.1
      have hN : Sset.P.Nlay ⟨i.val, by omega⟩ = N P N1 (i.val + 1) :=
        ReadoutAlong.stageSetup_P_Nlay W P N1 k (j + 1) _
      rw [Bridge.readout_sigma_succ, c3_readoff_Aamp _ _ _ P N1 ⟨i.val, by omega⟩ hN, hyx] at hq
      exact hlet.2.2.trans hq
    · change cB.carried.vthOldLoR * tiltScaleAt pd i ≤ varthetaIdx Sset.P (x t) i.castSucc
      have hread := Leaves.SteerOlderLayersUpperStatement.c3_R_vartheta_succ (Protocol.frameOf P pd)
          Sset.P y i.castSucc t
      have hicv : (i.castSucc : Fin (j + 1 + 1)).val = i.val := by simp
      rw [hicv, hyx] at hread
      by_cases hi0 : i.val = 0
      · have hq : varthetaIdx Sset.P (x t) i.castSucc = P.sStar := by
          rw [← hread, hi0]; exact hϑ1
        have hvthEq : cG.box.vthOldLoR * tiltScaleAt pd 0 ≤ P.sStar := hst.growthFacts.vthOld_one_lo
        have hb0 : cB.carried.vthOldLoR * tiltScaleAt pd 0 ≤ cG.box.vthOldLoR * tiltScaleAt pd 0 :=
          hst.initBS.b_vthOld_lo ⟨0, Nat.succ_pos j⟩
        rw [hq, hi0]
        exact hb0.trans hvthEq
      · have hq := (hϑc (i.val + 1) (by omega) (by have := i.isLt; omega)).1
        rw [hread, Skeleton.ReadoutDict.readout_sTilt_succ] at hq
        exact le_trans (mul_le_mul_of_nonneg_right hlet.2.1
            (hscale0 i (by have := i.isLt; omega)).le) hq
  have hspan : ∀ q : ℕ, 1 ≤ q → q + 1 ≤ j + 1 → t - S.tB (q + 1) ≤ W.CT / S.sigma q :=
    (hspans t ht).2
  refine ⟨hlower, ?_⟩
  rcases Leaves.SteerOlderLayersUpperStatement.stC_mem_carried_cases cB.carried pd (j + 1)
      hmem with ⟨i, hb⟩ | ⟨i, hb⟩ | ⟨i, hb⟩ <;> rw [hb]
  · change (x t).Omega ⟨i.val, _⟩ ≤ cB.carried.omOldHiR * sigAt pd i
    have hi2 : i.val + 2 ≤ j + 1 := by have := i.isLt; omega
    have hq := (hΩc (i.val + 1) (by omega) (by omega)).2.2.2.1
    rw [Leaves.SteerOlderLayersUpperStatement.c3_R_Omega_succ _ _ _ ⟨i.val, by omega⟩, hyx] at hq
    have hσeq : S.sigma (i.val + 1) = sigAt pd i := Bridge.readout_sigma_succ W P N1 k i.val
    have hσ : 0 < sigAt pd i := hsig i (by omega)
    have hs : 0 < S.sTilt P N1 k (i.val + 1 + 1) ∧ S.sTilt P N1 k (i.val + 1 + 1) ≤ epsS := by
      have := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt ⟨W, L, P, eps, epsS, dev, N1, k,
          C, cG, cB, cS, K, k1, j + 1⟩ hst (i.val + 2) (by omega)
        (by change i.val + 2 ≤ j + 1 + 1; omega)
      exact ⟨this.1, this.2.1⟩
    have hsp := hspan (i.val + 1) (by omega) (by omega)
    rw [hσeq] at hq hsp
    have hR0 : 0 ≤ L.kOmRate := by
      have h1 := hst.hDom.kOmRate_dom; have h2 := hst.hW.Cvth_gt; linarith
    have hdrift : L.kOmRate * sigAt pd i ^ 2 * S.sTilt P N1 k (i.val + 1 + 1) *
        (t - S.tB (i.val + 1 + 1)) ≤ L.kOmegaIncr * epsS * sigAt pd i :=
      omega_drift_le hσ hs.1 hs.2 hst.hεs.le hR0
        (by change 0 ≤ 2 * W.CS; have := hst.hW.CS_gt; linarith) hsp hst.hDom.kOmegaIncr_dom2
    have hwin := hst.hsmall.omega_window.2
    have hCW : cB.carried.omOldHiR = W.CW := by rw [hcBe']; rfl
    rw [hCW]
    nlinarith [hq, hdrift, hwin, hσ.le, mul_le_mul_of_nonneg_right hwin hσ.le]
  · change Readings.Aamp (setupAt pd (j + 1)).P (x t) ⟨i.val, _⟩ / sigAt pd i ^ 2 ≤
        1 + cB.carried.aOldTolR
    have hq := (hΩc (i.val + 1) (by omega) (by have := i.isLt; omega)).2.2.2.2.2.1
    have hN : Sset.P.Nlay ⟨i.val, by omega⟩ = N P N1 (i.val + 1) :=
      ReadoutAlong.stageSetup_P_Nlay W P N1 k (j + 1) _
    rw [c3_readoff_Aamp _ _ _ P N1 ⟨i.val, by omega⟩ hN, hyx] at hq
    have hσeq : S.sigma (i.val + 1) = sigAt pd i := Bridge.readout_sigma_succ W P N1 k i.val
    rw [hσeq] at hq
    rw [hcBe']
    exact hq.trans (c3_upper_letters_A (W := W) (P := P) hst.hsmall)
  · change varthetaIdx Sset.P (x t) i.castSucc ≤ cB.carried.vthOldHiR * tiltScaleAt pd i
    have hvthEq : cG.box.vthOldHiR = cB.carried.vthOldHiR := by rw [hcGe', hcBe']; rfl
    have hread := Leaves.SteerOlderLayersUpperStatement.c3_R_vartheta_succ (Protocol.frameOf P pd)
        Sset.P y i.castSucc t
    have hicv : (i.castSucc : Fin (j + 1 + 1)).val = i.val := by simp
    rw [hicv, hyx] at hread
    by_cases hi0 : i.val = 0
    · have hq : varthetaIdx Sset.P (x t) i.castSucc = P.sStar := by
        rw [← hread, hi0]; exact hϑ1
      have hone : P.sStar ≤ cG.box.vthOldHiR * tiltScaleAt pd 0 := hst.growthFacts.vthOld_one_hi
      rw [hq, ← hvthEq, hi0]
      exact hone
    · have hq := (hϑc (i.val + 1) (by omega) (by have := i.isLt; omega)).2
      rw [hread] at hq
      have hHc : StageAnalysis.HypH C P N1 k S (j + 1 + 1) := hst.hH
      have han := (InitGrowth.vartheta_at_tIn hHc (i.val + 1) (by omega)
          (by have := i.isLt; omega)).2
      have hvh : ∀ q : ℕ, 2 ≤ q → q ≤ j + 1 →
          (1 + C.varthetaUpTol) * S.sTilt P N1 k q ≤ cG.box.vthOldHiR * S.sTilt P N1 k q :=
            hst.growthFacts.vthOld_hi
      have hq2 := hvh (i.val + 1) (by omega) (by have := i.isLt; omega)
      have hs_eq : S.sTilt P N1 k (i.val + 1) = tiltScaleAt pd i :=
        Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k i.val
      rw [hs_eq] at han hq2
      rw [← hvthEq]
      exact hq.trans (han.trans hq2)

end BlendOlderLayersUpperStatement

open AffineCore.StageAnalysis Leaves.BlendOlderLayersUpperStatement in
/-- For every blend box index `n ≥ 10` and every generic stage, a blend-phase solution in the
assumed bands keeps the carried observable `n` below its recovered upper edge. Derived from
`OlderLayersDriftAlongStatement`. -/
theorem BlendOlderLayersUpperStatement.proof (hrec : OlderLayersDriftAlongStatement) :
    BlendOlderLayersUpperStatement := by
  intro n h10 d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (carriedB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hrec h10 hn
      hG hGsol hhit c
    hc x hx hx0 hA t ht).2

end AffineCore.Leaves
