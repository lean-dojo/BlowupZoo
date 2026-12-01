/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWdW
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

/-!
# Exporting clause (d) of Lemma S

We prove `ExportVorticityScaleBoundsStatement`, the export leaf that gives clause (d) of Lemma S,
the vorticities and the gradient scales, up to the landing time of stage `j + 1`.
-/

public section

open Set

namespace AffineCore.Leaves

namespace ExportVorticityScaleBoundsStatement

open Protocol StageAnalysis Skeleton.StageAux

/-- On the window of stage `j + 1` the gradient ratio of the previous layer stays within `kEpsA εs`
of `1`. -/
private theorem dr_epsA_sel (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hidx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements) :
    ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
      |d.S.Aamp d.P d.N1 d.j t / d.S.sigma d.j ^ 2 - 1| ≤ d.L.kEpsA * d.epsS := by
  intro t ht
  have hm : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have lv := CloseInstancesB.liveAt_top d hst hC hidx
  have lo := CloseInstances.lowerAt_top' d hst hC hCS
  have up := CloseInstancesB.upperAt_top d hst hC hidx hCS
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := up.root.2.2.2.2.2.2
  have hlen := up.holdTimeline.2.2.2.2.2.2.2
  have sel := CloseInstancesC.selectedAt_of d hst hm le_rfl lv lo hfal hlen
  have hTB : d.S.tIn (d.j + 1) ≤ d.S.tB (d.j + 1) := ht.1.trans ht.2
  have h413 := (lo.oldStrain _ sel.lam_mem (d.S.tB (d.j + 1))).2.2.2 hm
    (sel.bootBJ _ ⟨hTB, le_rfl⟩) sel.hypH_fam (sel.bootB_fam _ le_rfl) t ht
  have hε := h413.2.2.2.2.2.2.1
  unfold epsA at hε
  rw [Nat.add_sub_cancel, FamilyAtLam.atLam_Aamp_eq hfal ht (by omega)] at hε
  exact hε

/-- On the window of stage `j + 1` the vorticity of the previous layer stays above `-ε σ_j`. -/
private theorem dr_omega_prev_floor (d : LeafData) (hst : GenStanding d)
    {R : LeafData → StageBoxLists} (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements) :
    ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
      -(d.eps * d.S.sigma d.j) ≤ d.S.Omega d.j t := by
  have hj := hst.one_le
  have lo := CloseInstances.lowerAt_top' d hst hC hCS
  have up := CloseInstancesB.upperAt_top d hst hC hidxB hCS
  have hroot := up.root
  have hlam : d.S.lam (d.j + 1) ∈ Icc 0 (d.S.lamMax d.P d.N1 d.k (d.j + 1)) := hroot.2.2.2.2.1.1
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := hroot.2.2.2.2.2.2
  have hclos := lo.clos (d.S.lam (d.j + 1)) hlam
  have hσ : 0 ≤ d.S.sigma d.j := (hst.hH.sigma_pos d.j (by omega)).le
  have hεσ : 0 ≤ d.eps * d.S.sigma d.j := mul_nonneg hst.hε.le hσ
  intro t ht
  have heq : (familyReadout d.W d.P d.N1 d.k (d.j + 1) (d.S.lam (d.j + 1))).Omega d.j t =
      d.S.Omega d.j t := ((hfal.2 t ht).2 d.j hj (Nat.le_succ _)).2.2.2.2.2
  rcases le_or_gt t (d.S.tA (d.j + 1)) with hgr | hgr
  · have h0 : d.S.Omega d.j t = 0 := (up.holdLayerBelow.2.1 t ⟨ht.1, hgr⟩).1
    rw [h0]; linarith
  rcases le_or_gt t (d.S.tOne (d.j + 1)) with hbl | hstr
  · have h : |(familyReadout d.W d.P d.N1 d.k (d.j + 1) (d.S.lam (d.j + 1))).Omega d.j t| ≤
        d.L.kBlendPrev * d.epsS * d.S.sigma d.j := (hclos.2.1 t ⟨hgr.le, hbl⟩).2.1
    rw [heq] at h
    have hK : d.L.kBlendPrev * d.epsS * d.S.sigma d.j ≤ d.eps * d.S.sigma d.j :=
      mul_le_mul_of_nonneg_right hst.hsmall.blendPrev_eps hσ
    have := (abs_le.1 h).1
    linarith
  · have h : -(d.L.kOmegaPrev * d.epsS) * d.S.sigma d.j ≤
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) (d.S.lam (d.j + 1))).Omega d.j t :=
      (hclos.2.2 t ⟨hstr.le, ht.2⟩).2.2.2.2.2.2.2.2.2.1.1
    rw [heq] at h
    have hK : d.L.kOmegaPrev * d.epsS * d.S.sigma d.j ≤ d.eps * d.S.sigma d.j :=
      mul_le_mul_of_nonneg_right hst.hsmall.omPrev_eps hσ
    linarith

end ExportVorticityScaleBoundsStatement

open StageAnalysis Skeleton.StageAux Leaves.ExportVorticityScaleBoundsStatement in
/-- After a generic stage has run, clause (d) of Lemma S holds up to its landing time. -/
theorem ExportVorticityScaleBoundsStatement.proof : ExportVorticityScaleBoundsStatement := by
  intro d hst hCS hC _ _ hidx hF
  have up := CloseInstancesB.upperAt_top d hst hC hidx hCS
  have hN : 0 ≤ N d.P d.N1 (d.j + 1) :=
    zero_le_one.trans (ScheduleAux.one_le_N d.P d.N1 (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0)
      hst.hN1.le (d.j + 1))
  exact GenUpToWdW.dW_continue_sched hst.one_le hst.hW hst.hL hst.hε hst.hεs.le hst.hsmall
    hst.hschedF (by rw [hst.hCdef]; exact ⟨rfl, rfl⟩) hst.hH (by rw [hst.hCdef]; exact le_rfl)
    (by rw [hst.hCdef]; exact le_rfl) up.holdOlderLayers up.holdLayerBelow up.holdTimeline
      up.landingValues
    up.clockStep (dr_omega_prev_floor d hst hC hidx hCS) (dr_epsA_sel d hst hC hidx hCS)
    hst.hsmall.epsA_eps hN hF.d

end AffineCore.Leaves
