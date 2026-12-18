/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.LandingSigns
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.ModelHypParts
import AffineCore.Skeleton.Construction.StageAnalysis.RhoPrevMono
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Leaves.StepFacts
import AffineCore.Skeleton.Framework.StageAux.ModelHypOfItems
import AffineCore.Skeleton.Framework.StageAux.ReductionItemCores
import AffineCore.Skeleton.Framework.StageAux.SteerReductionVorticity
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import AffineCore.Skeleton.Framework.StageAux.OldStrainMains
import AffineCore.Skeleton.Framework.StageAux.SteerM3Core
import AffineCore.Skeleton.Framework.StageAux.SignsClosedTerm
import AffineCore.Skeleton.Framework.StageAux.SignsReach
import AffineCore.Skeleton.Proofs.Leaves.BlendTopAmplitudeLower

/-!
# The landing function at the largest kick

We prove `LandingNonnegAtMaxStatement`, the stage-schema leaf saying that at every generic stage the
landing function is nonnegative at the largest kick `λ_max`, given recovered runs of all phases for
every kick. The argument passes through the reduced steer system `StageAnalysis.steerSystemOf` of
the stage.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace LandingNonnegAtMaxStatement

open Protocol Skeleton.StageAux

/-- The sign at `λ_max` from the sign `Θ < 0` of the top layer at `t_b` along the family at `λ_max`
and the model hypothesis of the steer system of the readout family. -/
private theorem body (d : LeafData) (hst : GenStanding d)
    (hΘ : ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).Theta (Fin.last d.j) < 0)
    (hModel : (StageAnalysis.steerSystemOf d.P d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax)
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).ModelHyp ⟨d.P.eta, d.P.eta2⟩
      d.P.cLam d.dev) :
    0 ≤ (Readout.stageSetup d.pd d.j).landing d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).inp.lamMax := by
  have hχ₁ := LandingSigns.signs_chi1_pos hst.hdev_lt hModel.2.2.1
  obtain ⟨h1, h2, h3⟩ := LandingSigns.signs_window_order d.W d.P d.N1 d.k hst.one_le hst.hW.CS_gt
    (hst.hH.sigma_pos (d.j - 1) (by have := hst.one_le; omega)) hst.sched.Gam_pos hst.sched.Lam_pos
  have hs : Real.sin (d.S.sTilt d.P d.N1 d.k (d.j + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hst.sched.sTilt_pos
      (hst.sched.sTilt_lt.trans (by linarith [Real.pi_pos]))).ne'
  exact LandingSigns.landing_max_nonneg d.W d.P d.N1 d.k hst.one_le
    (hst.hH.sigma_pos d.j (Nat.lt_succ_self _)) (LandingSigns.signs_N_pos hst.hP hst.hN1.le _)
    hst.sched.Gam_pos.ne' hst.sched.logGain_pos.ne' hs hχ₁ (h1.trans (h2.trans h3)) hΘ hModel
    hst.once.endSign

/-- At a stage `j ≥ 1` the steer boxes of `recordOf` are the generic steer boxes. -/
private theorem signsMax_sBoxes_eq (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).sBoxes pd j =
      StageSetup.Boxes.ofList (BoxesGeneric.steerList d.cS pd j) (BoxesGeneric.steerC d.cS pd j)
      := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- The sign at `λ_max` from the model hypothesis of the steer system of the readout family, given
that the family solves the stage field and stays in the recovered steer bands for every kick. -/
private theorem ofModel (d : LeafData) (hst : GenStanding d)
    (hModel : (StageAnalysis.steerSystemOf d.P d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax)
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).ModelHyp ⟨d.P.eta, d.P.eta2⟩
      d.P.cLam d.dev)
    (hfam : ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax,
      ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th l)
          ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l) ∧
        EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l)
          ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
          (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).t1 d.pd.pr
            d.pd.th)) ∧
        ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
          ((recordOf d).sBoxes d.pd d.j).InRecovered
            ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l t)) :
    0 ≤ (Readout.stageSetup d.pd d.j).landing d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).inp.lamMax := by
  have hmax : 0 ≤ (Readout.stageSetup d.pd d.j).inp.lamMax := by
    have := LandingSigns.signs_lamMax_eq d.W d.P d.N1 d.k d.j
    exact (this ▸ hst.sched.lamMax_pos).le
  obtain ⟨-, _, hrec⟩ := hfam _ ⟨hmax, le_rfl⟩
  obtain ⟨i1, i2, i3⟩ := LandingSigns.signs_window_order d.W d.P d.N1 d.k hst.one_le hst.hW.CS_gt
    (hst.hH.sigma_pos (d.j - 1) (by have := hst.one_le; omega)) hst.sched.Gam_pos hst.sched.Lam_pos
  rw [signsMax_sBoxes_eq d d.pd hst.one_le] at hrec
  have hΘ := RecoverSPamp.steerEnd_Theta_neg d.cS d.pd d.j (hrec _ ⟨i3, le_rfl⟩)
    (hst.boxFacts.steer.pTopLoA_pos.trans hst.boxFacts.strictS.pTopLo)
    (LandingSigns.signs_target_pos d.W d.P d.N1 d.k d.j (LandingSigns.signs_N_pos hst.hP
      hst.hN1.le _))
  exact body d hst hΘ hModel

/-- At a stage `j ≥ 1` the growth boxes of `recordOf` are the generic growth boxes. -/
private theorem signsMax_gBoxes_eq (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).gBoxes pd j = StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG pd j)
      (BoxesGrowth.growthC d.cG pd j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- The model hypothesis of a steer system is monotone in its tolerance `δ`. -/
private theorem modelHyp_mono {M : StageAnalysis.SteerSystem} {pr : SteerProfiles} {cLam δ₁ δ₂ : ℝ}
    (h : M.ModelHyp pr cLam δ₁) (hδ : δ₁ ≤ δ₂) : M.ModelHyp pr cLam δ₂ :=
  ⟨h.1, Skeleton.StageAux.ModelHypParts.coeffBoxes_mono h.2.1 hδ,
    Skeleton.StageAux.ModelHypParts.steerData_mono h.2.2.1 hδ, h.2.2.2.1, h.2.2.2.2⟩

/-- The vorticity item of the steer reduction at `λ_max`, from the steer facts and the steer
  reduction hypothesis along the readout family. -/
private theorem steerReductionVorticity_at_max (d : LeafData) (hst : GenStanding d)
    (hF : SteerClosedFacts.SteerFacts d.W d.P d.epsS d.N1 d.k d.j
      (Readout.stageSetup d.pd d.j).inp.lamMax ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (hhyp : StageAnalysis.SteerReductionHyp d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax)
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) :
    StageAnalysis.SteerReductionVorticity d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax)
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) := by
  have hj := hst.one_le
  obtain ⟨hCφ, hCϑ, hcLam, hH2, hη, hη₂, hη1, hη₂0, hkK0, hkA0, hkE0⟩ :=
    SteerReductionVorticity.letters d.W d.L d.P hst.hW hst.hL hst.hP hst.hPW
  obtain ⟨-, h2m, hH, -⟩ := id hhyp
  have hHH := hH.1
  have hσS : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).sigma = d.S.sigma := rfl
  have hclk : SchedClockLaw d.W d.P d.N1 d.S.sigma d.j := by
    refine ⟨?_, fun j' hj1 hjn ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hσS]; exact hHH.sigma_zero
    · rw [← hσS]; exact hHH.sigma_pos j' (by omega)
    · have := (hHH.clock_all j' hj1 (by omega)).1; rw [← hσS]; exact this
    · have := (hHH.clock_all j' hj1 (by omega)).2; rw [← hσS]; exact this
  obtain ⟨-, -, hS3, -⟩ := hst.hschedF (d.j + 1) hclk
  obtain ⟨hs0, hsle, hϖeq, hϖ, -⟩ := hS3.1 (d.j + 1) h2m le_rfl
  have hϖ0 : 0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).varpi d.P d.N1 d.k (d.j + 1) := by
    have h : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax).varpi d.P d.N1 d.k (d.j + 1) =
        logGain d.P d.N1 d.k (d.j + 1) * (familyReadout d.W d.P d.N1 d.k (d.j + 1)
        (Readout.stageSetup d.pd d.j).inp.lamMax).sTilt d.P d.N1 d.k (d.j + 1) := hϖeq
    rw [h]
    exact mul_nonneg hst.sched.logGain_pos.le (le_of_lt hs0)
  have htin : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).tIn (d.j + 1) ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1)
      (Readout.stageSetup d.pd d.j).inp.lamMax).tOne (d.j + 1) := by
    rw [hF.tIn_eq, hF.tOne_eq]; exact hF.tIn_le_tOne
  have hlo : Readout.tIn (protocolData d.W.CS d.P d.N1 d.k) d.j ≤ (familyReadout d.W d.P d.N1
      d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax).tOne (d.j + 1) := by
    rw [hF.tOne_eq]; exact hF.tIn_le_tOne
  exact SteerReductionVorticity.of_instance d.W d.L d.P d.eps d.epsS d.N1 d.k (by omega)
    (Readout.stageSetup d.pd d.j).inp.lamMax ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
    hCφ hCϑ hcLam hH2 hη hη₂ hη1 hη₂0 hkK0 hkA0 hkE0 hst.hsmall.epss_le_half hst.hsmall.halfKappa
    hst.hsmall.epsA_one hst.hDom.kRed_dom_c2 hst.hDom.kRed_dom_c3 hst.hDom.kRed_dom_d3
    hst.hDom.kRed_dom_d2 hs0 hsle hϖ0 hϖ hF.sol htin hF.Gam_pos hF.Lam_pos

/-- The sign at `λ_max` from recovered growth, blend and steer runs for every kick. -/
theorem ofItems (d : LeafData) (hst : GenStanding d)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr
      d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).virtualGrowth
        d.pd.pr d.pd.th t))
    (hsolG : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
        (Readout.stageSetup d.pd d.j).thor
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th))
    (heq : EqOn ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th) ((Readout.stageSetup d.pd
      d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hrecB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ((Readout.stageSetup
      d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr
        d.pd.th t))
    (hfam : ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax,
      ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th l) ((Readout.stageSetup
      d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb
      d.pd.pr d.pd.th)
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l) ∧
        EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l) ((Readout.stageSetup d.pd
        d.j).preSteer d.pd.pr d.pd.th)
          (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).t1 d.pd.pr
            d.pd.th)) ∧
        ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ((Readout.stageSetup d.pd
        d.j).tb d.pd.pr d.pd.th),
          ((recordOf d).sBoxes d.pd d.j).InRecovered ((Readout.stageSetup d.pd d.j).family d.pd.pr
            d.pd.th l t)) :
    0 ≤ (Readout.stageSetup d.pd d.j).landing d.pd.pr d.pd.th (Readout.stageSetup d.pd
    d.j).inp.lamMax := by
  have hj := hst.one_le
  have hmax : 0 ≤ (Readout.stageSetup d.pd d.j).inp.lamMax := by
    have := LandingSigns.signs_lamMax_eq d.W d.P d.N1 d.k d.j
    exact (this ▸ hst.sched.lamMax_pos).le
  have hl : (Readout.stageSetup d.pd d.j).inp.lamMax ∈ Icc 0 (Readout.stageSetup d.pd
      d.j).inp.lamMax := ⟨hmax, le_rfl⟩
  obtain ⟨hsol, hpre, hrec⟩ := hfam _ hl
  obtain ⟨i1, i2, i3⟩ := LandingSigns.signs_window_order d.W d.P d.N1 d.k hj hst.hW.CS_gt
    (hst.hH.sigma_pos (d.j - 1) (by omega)) hst.sched.Gam_pos hst.sched.Lam_pos
  have hrec' := hrec
  rw [signsMax_sBoxes_eq d d.pd hj] at hrec'
  have hrecB' := hrecB
  rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at hrecB'
  have hG' := hG
  rw [signsMax_gBoxes_eq d d.pd hj] at hG'
  have htb : (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ≤ (Readout.stageSetup d.pd d.j).thor
      := SignsReach.tb_le_thor_of_standing d hst hG hsolG
  have htarget := LandingSigns.signs_target_pos d.W d.P d.N1 d.k d.j
    (LandingSigns.signs_N_pos hst.hP hst.hN1.le _)
  have hUa : BoxesGeneric.blendStart d.pd d.j ∈ (Readout.stageSetup d.pd d.j).U d.pd.th :=
    hsolG.mem _ ⟨i1, i2.trans (i3.trans htb)⟩
  have hfamG : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (Readout.stageSetup d.pd
      d.j).inp.lamMax) ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)) :=
    fun t ht ↦ (hpre ⟨ht.1, ht.2.trans i2⟩).trans (heq ht)
  have ht1 : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).tOne (d.j + 1) = (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th :=
      Bridge.readout_tOne_succ d.W d.P d.N1 d.k d.j
  have htB : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).tB (d.j + 1) = (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th :=
      Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
  have hgain :=
      Construction.StageAnalysis.RhoPrevMono.rhoPrev_nondecreasing_along_member_of_boxes d hst
    hsol hfamG hG hpre hrecB hrec
  have h13d : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax).rho
      d.j t - (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).rho d.j (Readout.tIn d.pd d.j) := by
    intro t ht
    have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j := ⟨ht.1, ht.2⟩
    have hw0 : Readout.tIn d.pd d.j ≤ Readout.tIn d.pd d.j ∧ Readout.tIn d.pd d.j ≤ Readout.tB
        d.pd d.j :=
      ⟨le_rfl, ht.1.trans ht.2⟩
    have hj1 : d.j - 1 + 1 = d.j := by omega
    have hz := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k (Readout.stageSetup d.pd
        d.j).inp.lamMax (t := t) hw ⟨d.j - 1, by omega⟩
    have hz0 := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k (Readout.stageSetup d.pd
        d.j).inp.lamMax
      (t := Readout.tIn d.pd d.j) hw0 ⟨d.j - 1, by omega⟩
    simp only [hj1] at hz hz0
    have hg := hgain t ht
    unfold SkeletonReadout.rho
    rw [hz, hz0]
    unfold Readings.rho at hg
    have hx0 : (Readout.stageSetup (protocolData d.W.CS d.P d.N1 d.k) d.j).family (protocolData
        d.W.CS d.P d.N1 d.k).pr (protocolData d.W.CS d.P d.N1 d.k).th
        (Readout.stageSetup d.pd d.j).inp.lamMax (Readout.tIn d.pd d.j) =
        (Readout.stageSetup (protocolData d.W.CS d.P d.N1 d.k) d.j).x0 := by
      rw [show Readout.tIn d.pd d.j = (Readout.stageSetup d.pd d.j).tin from
        (Bridge.stage_times_eq d.pd d.j).1]
      exact ODE.flow_self
    rw [hx0]
    have hprev : (BoxesGeneric.prevIdx d.j : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ :=
      Fin.ext (by simp [BoxesGeneric.prevIdx])
    rw [hprev] at hg
    exact hg
  have hhyp := StepFacts.steerReductionHyp_of_recovered d hst hl
      (hpre ⟨i1.trans i2, le_rfl⟩) htb hsol
    (t' := (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) (by rw [ht1, htB]; exact ⟨i3, le_rfl⟩)
    hrec' hUa htarget hG' hfamG hrecB' hpre h13d
  have hF : SteerClosedFacts.SteerFacts d.W d.P d.epsS d.N1 d.k d.j (Readout.stageSetup d.pd
      d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) := by
    obtain ⟨-, h2m, hH, hB, hBJ, ht1', ht2', -, hl0, hl1, -, hχ1, -⟩ := id hhyp
    have hχ : 0 < StageAnalysis.chiOne
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax) (d.j + 1) := by
      have h := hχ1.1
      simp only [Window.relTol] at h
      linarith [hst.hsmall.halfChi1]
    exact SteerClosedFacts.facts_of_solves hst.hW hst.hP hst.hsmall hst.hschedF (by omega) hsol hH
        hB
      hBJ ht1' ht2' hl0 hl1 hχ
  have h13a := OldStrainMains.oldStrainAngles_familyReadout d.W d.L d.P d.eps d.epsS d.N1
      d.k hst.hW hst.hP
    hst.hεle hst.hεs hst.hsmall hst.hschedF d.j (Readout.stageSetup d.pd d.j).inp.lamMax
    ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) hsol
    hst.hDom.kTheta0_dom hst.hDom.kPsi_dom hst.hsmall.oldTilt_neg
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hb13 : StageAnalysis.OldStrainErrors d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) :=
    OldStrainErrorsCore.main d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1)
    (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1) _
      hst.hW.cW_pos (by linarith only [hst.hW.CW_gt, hst.hW.vbar_gt]) hst.hW.cvth_pos
      (by linarith only [hst.hW.Cvth_gt]) (by linarith only [hst.hPW.CWall_gt, hst.hP.cLam_pos])
      hε4 hst.hεs hst.hsmall.epss_le_half hst.hP.sStar_pos hst.hPW.sStar_le
      (by linarith only [hst.hP.one_le_A0])
      (Stage1SteerMass.ProfileFacts.of_admissible hst.hP).eta_range
      hst.hL.kE23_pos.le hst.hL.kE1_pos.le hst.hL.kSigmaSum_pos.le hst.hDom.kE23_dom
      hst.hDom.kE1_dom
      hst.hDom.kSigmaSum_dom hst.hDom.kSigmaEps_dom hst.hDom.kOldGrad_dom hst.hDom.kF_dom
      (fun _ _ ↦ rfl) hst.hschedF h13a
  have hs := SignsClosedTerm.signs_body hst.hW hst.hL hst.hDom hst.hP hst.hsmall hst.hεs
      hst.hschedF hF
    hhyp hb13
    (by nlinarith [hst.hDom.kRed_dom_c2, hst.hsmall.kRed_eighth, hst.hL.kEpsA_pos,
      hst.hL.kKappa_pos, hst.hεs])
    (by nlinarith [hst.hDom.kRed_dom_d4, hst.hsmall.kRed_eighth, hst.hεs])
  have hneg : ∀ t ∈ Icc (Readout.tOne (protocolData d.W.CS d.P d.N1 d.k) d.j)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th), (familyReadout d.W d.P d.N1 d.k (d.j +
        1) (Readout.stageSetup d.pd d.j).inp.lamMax).Theta (d.j + 1) t < 0 := by
    intro t ht; rw [← hF.tOne_eq] at ht; exact (hs t ht).1
  have hE2 : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).tIn (d.j + 1)) ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      |(familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax).E2 (d.j
          + 1) t| ≤ d.L.kE23 * StageAnalysis.frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k
              (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1) := by
    intro t ht
    obtain ⟨-, h2m, hH, hB, hBJ, -⟩ := id hhyp
    exact (hb13 h2m hBJ hH hB t ht).1
  have h1 : StageAnalysis.SteerReductionLength d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) :=
    ReductionItemCores.steerReductionLength_of_steerFacts hst.hL hst.hDom hst.hP hst.hεs
      hF hhyp hneg hE2
  have h4 : StageAnalysis.SteerReductionAmplitude d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) := by
    refine ReductionItemCores.steerReductionAmplitude_of_theta hF.Gam_pos ?_
        (hF.N_ne (d.j + 1) (by omega))
      hF.chiOne_pos.ne' ?_ ?_ (fun t ht ↦ (hs t ht).1)
    · exact hF.sigma_pos.ne'
    · intro t ht
      rw [hF.tOne_eq] at ht
      exact hF.hasDerivAt_Theta_top ht
    · rw [hF.tOne_eq]
      exact hF.continuousOn_Theta_top
  have h2 := steerReductionVorticity_at_max d hst hF hhyp
  have hold : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
      d.j).inp.lamMax).tIn (d.j + 1)) ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      |∑ i ∈ Finset.range (d.j + 1 - 1), (familyReadout d.W d.P d.N1 d.k (d.j + 1)
      (Readout.stageSetup d.pd d.j).inp.lamMax).Aamp d.P d.N1 i t * Real.sin ((familyReadout d.W
        d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax).thetaPair i (d.j + 1) t)| ≤
        d.L.kOldGrad * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax).sigma (d.j + 1 - 1) ^ 2 * (familyReadout d.W d.P d.N1 d.k (d.j + 1)
        (Readout.stageSetup d.pd d.j).inp.lamMax).sTilt d.P d.N1 d.k (d.j + 1) := by
    intro t ht
    obtain ⟨-, h2m, hH, hB, hBJ, -⟩ := id hhyp
    obtain ⟨-, -, -, -, -, -, hold', -⟩ := hb13 h2m hBJ hH hB t ht
    exact hold'
  have h3 : StageAnalysis.SteerReductionSlope d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k
      (d.j + 1) (Readout.stageSetup d.pd d.j).inp.lamMax) (d.j + 1) (Readout.stageSetup d.pd
        d.j).inp.lamMax
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) := fun _ ↦
    SteerM3Core.steerReductionSlope_core hst.hP hst.hL hst.hDom hst.hεs hst.hsmall hF hhyp hneg hold
  have hM := ModelHypOfItems.modelHyp_of_items hst.hL hst.hεs hF hhyp h1 h2 h3 h4
  exact ofModel d hst (modelHyp_mono hM (le_of_eq hst.hdevEq.symm)) hfam

end LandingNonnegAtMaxStatement

open Leaves.LandingNonnegAtMaxStatement in
/-- At every generic stage, given recovered runs of all three phases for every kick in `[0, λ_max]`,
the landing function at `λ_max` is nonnegative. -/
theorem LandingNonnegAtMaxStatement.proof : LandingNonnegAtMaxStatement := by
  intro d hst hG hgsol _ heq _ hB hfam
  exact ofItems d hst hG hgsol heq hB hfam

end AffineCore.Leaves
