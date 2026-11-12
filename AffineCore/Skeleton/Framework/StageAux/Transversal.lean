/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
public import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

/-!
# The amplitude crosses its target transversally

`transversal_of_standing` fills `TransversalSlot`: in standing, with the stage conclusions, the
amplitude of the newest layer on the readout has a positive derivative at the hit time `tA`. Since
`Pamp' = -a Omega`, this amounts to `a Omega < 0` at the hit.
-/

public section

open Set Filter

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Transversal

open Protocol Leaves TopPairSign

/-- In standing with the stage conclusions, the readout amplitude `Pamp` of layer `j + 1` has a
positive derivative at its hit time `tA (j + 1)`. -/
@[expose] def TransversalSlot : Prop :=
  ∀ d : LeafData, GenStanding d →
    Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j) →
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (d.S.Pamp (d.j + 1)) c (d.S.tA (d.j + 1))

/-- The slot `TransversalSlot` holds. -/
theorem transversal_of_standing : TransversalSlot := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst hC
    dsimp only [Leaves.LeafData.pd, Leaves.LeafData.S] at hC ⊢
    have hI := hst.initBS
    have hHg := hst.hitsGap
    have hG := hst.growthFacts
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨ n, rfl ⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    set pd := Protocol.protocolData W.CS P N1 k
    set Sset := Readout.stageSetup pd (n + 1)
    set F := BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1)
    have hidx := (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hPF := InitGeneric.planting_facts_of_hypH hst.hH hidx
    obtain ⟨ hlam0, hlamM ⟩ := hC.lam_mem
    have hlam : Sset.lam pd.pr pd.th ∈ Icc 0 Sset.inp.lamMax := ⟨hlam0.le, hlamM⟩
    have hsol := hC.family_solves _ hlam
    have hta1 : Sset.tin < Sset.ta pd.pr pd.th := hC.ta_mem.1
    have hΓ : 0 < Sset.inp.Gam := by
      have h := ReadoutDict.readout_Gam_succ W P N1 k (n + 1)
      have h' : 0 < (readout W P N1 k).Gam P N1 k (n + 1 + 1) := hst.sched.Gam_pos
      rw [h] at h'; exact h'
    have hΛ : 0 < Sset.inp.Lam := by
      have h := ReadoutDict.readout_Lam_succ W P N1 k (n + 1)
      have h' : 0 < SkeletonReadout.Lam P N1 k (n + 1 + 1) := hst.sched.Lam_pos
      rw [h] at h'; exact h'
    have hblend : Sset.inp.blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k (n + 1)
    have hsteer : Sset.inp.steerLen = 1 + 1 / Sset.inp.Lam :=
      ReadoutDict.inputs_steerLen W P N1 k (n + 1)
    have hta2 : Sset.ta pd.pr pd.th < Sset.tb pd.pr pd.th := by
      change Sset.ta pd.pr pd.th < Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam +
          Sset.inp.steerLen / Sset.inp.Gam
      rw [hblend, hsteer]
      have h1 : 0 < 1 / Sset.inp.Gam := by positivity
      have h2 : 0 < (1 + 1 / Sset.inp.Lam) / Sset.inp.Gam := by positivity
      linarith
    have hta : Sset.ta pd.pr pd.th ∈ Ioo Sset.tin (Sset.tb pd.pr pd.th) := ⟨hta1, hta2⟩
    have hder := (Along.hasDerivAt_Theta hsol hta (Fin.last (n + 1))).neg
    have heq : Sset.family pd.pr pd.th (Sset.lam pd.pr pd.th) (Sset.ta pd.pr pd.th) =
        Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) :=
      hC.family_eq_growth _ hlam ⟨hta1.le, le_rfl⟩
    have htf : Sset.tin + BoxesGrowth.taMaxG cG pd (n + 1) ≤ Sset.thor := hG.taMax_fit
    have ht0 : 0 ≤ BoxesGrowth.taMaxG cG pd (n + 1) := hG.taMax_nonneg
    have htaG : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor :=
      ODE.hitTime_mem (show Sset.tin ≤ Sset.thor by linarith)
    have hGta : (BoxesGrowth.growthBoxes cG.box Sset.P F).InRecovered
        (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) := by
      have h := (StageSetup.Boxes.toRunData_recovered _ _).1 (hC.growth_recovered _ htaG)
      rwa [HitsStanding.recordOf_gBoxes_of_one_le _ pd hj] at h
    have hΘx0 : Sset.x0.Theta (Fin.last (n + 1)) = Sset.inp.seed := hPF.top_Theta
    have hS0 : F.seedAmp = -Sset.inp.seed := by
      change Readings.Pamp Sset.x0 (Fin.last (n + 1)) = _
      unfold Readings.Pamp; rw [hΘx0]
    have hseed : Sset.inp.seed < 0 := hG.seed_neg
    have hslt : -Sset.inp.seed < Sset.inp.target := hG.seed_lt_target
    have hPta : Readings.Pamp (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th))
        (Fin.last (n + 1)) = Sset.inp.target :=
      hC.hit
    have hu : 0 < Readings.slope (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th))
        (Fin.last (n + 1)) :=
      RecoverBPampBoxes.slope_blendStart_pos cG pd (n + 1) hHg.rLoR_pos hHg.ustar0_pos
        (by rw [hS0]; linarith) hPta
        (by rw [hS0]; exact hslt.le) hGta
    have hΘ : (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)).Theta
        (Fin.last (n + 1)) < 0 := by
      unfold Readings.Pamp at hPta; linarith
    have hΩ := Omega_neg_of_slope_pos _ _ hΘ hu
    have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
      fun τ ↦ RecoverGParentCore.eta_mem_unit hst.hP τ
    have hnum := hHg.floor_num_pos
    have ha : 0 < Readings.acoef pd.pr.eta Sset.P (Sset.ta pd.pr pd.th)
        (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th)) (Fin.last (n + 1)) := by
      have hfloor := HitsFromBoxes.acoef_top_ge_of_inRecovered cG.box Sset.P F pd.pr.eta
          (Sset.ta pd.pr pd.th) _ hj
        hη (PlantingSlopeAt.ramp_parent_eq_one_of_le hst.hH hst.hP hta1.le) hG.nlay_pos
        hHg.aPrevR_le_one hHg.vthTopLo_nonneg hHg.vthTopHi_le hHg.sig_pos hnum.le hGta
      refine lt_of_lt_of_le ?_ hfloor
      unfold HitsFromBoxes.acoefLoPoint
      exact div_pos hnum (mul_pos hG.nlay_pos hHg.chiHiR_pos)
    refine ⟨-(Readings.acoef pd.pr.eta Sset.P (Sset.ta pd.pr pd.th)
        (Sset.family pd.pr pd.th (Sset.lam pd.pr pd.th) (Sset.ta pd.pr pd.th)) (Fin.last (n + 1)) *
        (Sset.family pd.pr pd.th (Sset.lam pd.pr pd.th) (Sset.ta pd.pr pd.th)).Omega
          (Fin.last (n + 1))), ?_, ?_⟩
    · rw [heq]; nlinarith
    · have htA : (readout W P N1 k).tA (n + 1 + 1) =
          Sset.ta pd.pr pd.th := Bridge.readout_tA_succ W P N1 k (n + 1)
      change HasDerivAt ((readout W P N1 k).Pamp (n + 1 + 1)) _ ((readout W P N1 k).tA (n + 1 + 1))
      rw [htA]
      have hwin := (hst.idx (n + 1) (Nat.lt_succ_self _)).1
      have hev : ∀ᶠ t in nhds (Sset.ta pd.pr pd.th), (readout W P N1 k).Pamp (n + 1 + 1) t =
          Readings.Pamp (Sset.family pd.pr pd.th (Sset.lam pd.pr pd.th) t) (Fin.last (n + 1)) := by
        have hnb : Ioo Sset.tin (Sset.tb pd.pr pd.th) ∈ nhds (Sset.ta pd.pr pd.th) :=
          Ioo_mem_nhds hta1 hta2
        refine Filter.mem_of_superset hnb fun t ht ↦ ?_
        have hi : Readout.stageIndex pd t = n + 1 :=
          hwin t ⟨show Readout.tIn pd (n + 1) ≤ t from ht.1.le, show t <
            Readout.tIn pd (n + 1 + 1) from ht.2⟩
        exact Bridge.readout_Pamp_eq W P N1 k hi (Fin.last (n + 1))
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      exact hder

end Transversal
end StageAux
end Skeleton
end AffineCore
