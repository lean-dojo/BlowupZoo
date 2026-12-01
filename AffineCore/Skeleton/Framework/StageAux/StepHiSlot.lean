/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.HoldGeneric
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue

public import AffineCore.Skeleton.Framework.StageAux.StepHiRow
public import AffineCore.Skeleton.Framework.StageAux.FamilyDict
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline

/-!
# The mass slot of step H (i)

We fill `StepHiRow.HoldAfterLandingMassSlot`, the bound on `∫ |ahat_m|` over the hold of layer `m`
after its landing, and so proves step H (i) at every stage (`holdAfterLandingStatement`). On the
hold the family members agree with the growth solution of the next stage
(`family_eq_virtualGrowth`), and the mass is computed from the hold letters.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace StepHiSlot

open StageAnalysis Protocol

/-- With regular inputs, no default and `ta ≤ tb`, every member of the landing family agrees with
the growth solution on `[tin, ta]`, by uniqueness of solutions of the growth field. -/
theorem family_eq_virtualGrowth {pr : SteerProfiles} {th : StageField.Thresholds} {n : ℕ}
    {S : Protocol.StageSetup n} (H : S.RegularInputs pr th) (hnd : S.NoDefault pr th)
    {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) (hta : S.ta pr th ≤ S.tb pr th) :
    EqOn (S.family pr th l) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) := by
  have hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.family pr th l) :=
    (RunGlue.solvesOn_family_restrict H hnd hl hta).congr_field
      fun t ht ↦ Protocol.StageSetup.agree_growth_of H l t _ ht.2.le
  have h0 : S.family pr th l S.tin = S.virtualGrowth pr th S.tin := by
    unfold Protocol.StageSetup.family Protocol.StageSetup.virtualGrowth
    rw [ODE.flow_self, ODE.flow_self]
  exact RunGlue.uniqueSolutions_growthField H S.tin (S.ta pr th) (S.ta pr th) le_rfl _ _ hx
    (HoldGeneric.virtualGrowth_solvesOn_ta H hnd) h0

/-- The slot `StepHiRow.HoldAfterLandingMassSlot` holds. -/
theorem holdMass_slot : StepHiRow.HoldAfterLandingMassSlot := by
  intro W L P ε εs N1 k _ hLv hLD hP _ _ _ hεs hse _ hsf m hm2 hnd hH hidx hGEB hGhb h413 hcl hvi
    _ _ hlv hclk
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hΓ, hΛ, -, hsin, -, hN1, -⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k)
        hse hsf (n + 2)
    (by omega) hH
  have hNm : 1 < N P N1 (n + 2) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hS15⟩ :=
      hsf (n + 2) (OldStrainErrorsCore.clockLaw W L P ε εs N1 k
        (Protocol.readout W P N1 k) (n + 2) hH)
    exact (hS15 (n + 2) (by omega) le_rfl).1
  have hGam := StageAnalysis.HoldTimelineStatement.inputs_Gam W P N1 k n
  have hLam := StageAnalysis.HoldTimelineStatement.inputs_Lam W P N1 k n
  have hhorz := StageAnalysis.HoldTimelineStatement.inputs_horizon W P N1 k n
  have H : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).RegularInputs
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by
    refine ReadoutAlong.regularInputs_protocolData W hP N1 k (n + 1)
        (StageAnalysis.HoldTimelineStatement.N_ne_zero P hN1) ?_ ?_ ?_
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact hΓ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam
      rw [hLam]
      exact hΛ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact div_nonneg zero_le_one hΓ.le
  have hσn : 0 < (Protocol.readout W P N1 k).sigma n := hH.1.sigma_pos n (by omega)
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by
    rfl
  have htBIn : (Protocol.readout W P N1 k).tB (n + 1) = (Protocol.readout W P N1 k).tIn (n + 2) :=
    Bridge.readout_tB_eq_tIn_succ W P N1 k n
  have hAOne : (Protocol.readout W P N1 k).tA (n + 2) <
      (Protocol.readout W P N1 k).tOne (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tOne W P N1 k (n + 1), hGam]
    exact lt_add_of_pos_right _ (by positivity)
  have hOneB : (Protocol.readout W P N1 k).tOne (n + 2) <
      (Protocol.readout W P N1 k).tB (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tB W P N1 k (n + 1), hGam]
    have : 0 < steerRate P (n + 1 + 1) (logGain P N1 k (n + 1 + 1)) := hΛ
    exact lt_add_of_pos_right _ (by positivity)
  have haB : (Protocol.readout W P N1 k).tA (n + 2) ≤ (Protocol.readout W P N1 k).tB (n + 2) :=
    (hAOne.trans hOneB).le
  have hab : (Protocol.readout W P N1 k).tB (n + 1) ≤ (Protocol.readout W P N1 k).tA (n + 2) := by
    rw [htB]
    exact (HoldGeneric.ta_mem hnd).1
  have hmax : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).lamMax
    rw [StageAnalysis.HoldTimelineStatement.inputs_lamMax]
    change 0 ≤ steerRange P (n + 2) (logGain P N1 k (n + 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 2))
      ((Protocol.readout W P N1 k).sigma (n + 2 - 1))
    unfold steerRange
    rw [ite_eq_right (by omega)]
    have := hP.cLam_pos
    exact (mul_pos (mul_pos this hΛ) hsin).le
  have hlamS := RunGlue.selected_lam_mem (pr := (protocolData W.CS P N1 k).pr)
      (th := (protocolData W.CS P N1 k).th)
    (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)) hmax
  have hlamR : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈
        Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) := by
    rw [← StageAnalysis.HoldTimelineStatement.inputs_lamMax]
    exact hlamS
  obtain ⟨hboot, -, -⟩ := hcl _ hlamR
  have hseed : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).growthAmp
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin <
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target := by
    rw [StageAnalysis.HoldTimelineStatement.growthAmp_tin]
    change -thetaSeed P N1 k (n + 2) < N P N1 (n + 2) ^ (beta - 1)
    unfold thetaSeed
    rw [neg_neg]
    refine Real.rpow_lt_rpow_of_exponent_lt hNm ?_
    unfold seedSlack beta
    linarith
  obtain ⟨hta_mem, _, _⟩ := RunGlue.growthAmp_hits H hnd hseed
  have hta_tb : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    have h := haB
    rw [Bridge.readout_tA_succ, Bridge.readout_tB_succ] at h
    exact h
  have hinA : (Protocol.readout W P N1 k).tIn (n + 2) ≤ (Protocol.readout W P N1 k).tA (n + 2) := by
    rw [← htBIn]; exact hab
  have h1tin : 1 ≤ (Protocol.readout W P N1 k).tIn (n + 2) :=
    HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hidxT : Readout.stageIndex (protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2)) = n + 2 - 1 := by
    grind
  have hHfam := HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (m := n + 2) (by omega)
    ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) hidxT h1tin hH
  have hJ : BootBJ W (Protocol.familyReadout W P N1 k (n + 2)
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) := by
    refine ⟨hinA, haB, ?_⟩
    change (Protocol.readout W P N1 k).tA (n + 2) - (Protocol.readout W P N1 k).tIn (n + 2) ≤
      W.CS / (Protocol.readout W P N1 k).sigma (n + 2 - 2)
    have h : (Protocol.readout W P N1 k).tA (n + 2) ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).thor := by
      rw [Bridge.readout_tA_succ]
      exact hta_mem.2
    have e : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).thor =
        (Protocol.readout W P N1 k).tIn (n + 2) + W.CS / (Protocol.readout W P N1 k).sigma n := by
      change _ + (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).horizon = _
      rw [hhorz, Bridge.readout_tIn_succ]
      rfl
    rw [e] at h
    rw [show n + 2 - 2 = n from rfl]
    linarith
  have hbootA : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 2)
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) :=
    ⟨fun t ht ↦ hboot.1 t ⟨ht.1, ht.2.trans haB⟩, fun t ht ↦ hboot.2 t ⟨ht.1, ht.2.trans haB⟩⟩
  have hctrl :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tA (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2)
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).psidot t =
        (Protocol.familyReadout W P N1 k (n + 2)
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).feedback P N1 k (n + 2 - 1) t := by
    intro t ht
    have htB' : (Protocol.readout W P N1 k).tB (n + 2) =
        Readout.tB (protocolData W.CS P N1 k) (n + 1) :=
      Bridge.readout_tB_succ W P N1 k (n + 1)
    have htIn' : (Protocol.readout W P N1 k).tIn (n + 2) =
        Readout.tIn (protocolData W.CS P N1 k) (n + 1) :=
      Bridge.readout_tIn_succ W P N1 k (n + 1)
    have htA' : (Protocol.readout W P N1 k).tA (n + 2) =
        Readout.tA (protocolData W.CS P N1 k) (n + 1) :=
      Bridge.readout_tA_succ W P N1 k (n + 1)
    exact FamilyDict.fam_growth_control_of_bootB W P ε N1 k _ (by omega) H
        (t' := (Protocol.readout W P N1 k).tB (n + 2))
      (by rw [htB']) hboot ⟨by rw [← htIn']; exact ht.1, ht.2.trans haB⟩
        (by rw [← htA']; exact ht.2)
  obtain ⟨hτw, -, -, -, -⟩ := hGhb _ hlamR (by omega) hJ hHfam hbootA hctrl
  have hτ : (Protocol.readout W P N1 k).tA (n + 2) - (Protocol.readout W P N1 k).tB (n + 1) ≤
      (1 + L.kTau * εs) * (logGain P N1 k (n + 2) /
        (Protocol.readout W P N1 k).Gam P N1 k (n + 2)) := by
    rw [htBIn, ← StepHiRow.Lam_eq_logGain P N1 k (m := n + 2) (by omega)]
    exact hτw
  exact HoldMassLetters.holdMass_of_hypH_sharp hLv hP hεs hse hsf (by omega) hH hvi hab haB hτ
    hse.holdMass_small2 hLD.kHoldMass_dom3

/-- Step H (i) holds at every stage. -/
theorem holdAfterLandingStatement : HoldAfterLandingStatement :=
  StepHiRow.holdAfterLandingStatement_of_massSlot holdMass_slot

end StepHiSlot
end StageAux
end Skeleton
end AffineCore
