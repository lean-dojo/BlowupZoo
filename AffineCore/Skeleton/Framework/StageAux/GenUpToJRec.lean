/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CloseTimes

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToJ
import AffineCore.Skeleton.Framework.StageAux.Transversal
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The export leaf of Lemma S (J)

`export_J`: the export leaf `ExportJunctionRegularityStatement` of part (J), from the crossing of
the target by the amplitude of the new layer with positive speed at `tA`
(`Transversal.transversal_of_standing`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToJRec

open Leaves

/-- The export leaf `ExportJunctionRegularityStatement`: after a generic stage has run and clause
(c) holds up to its landing time, the junction regularity of Lemma S holds up to that time. -/
theorem export_J : ExportJunctionRegularityStatement := by
  intro d hst _ hC hT hSN hIdx hprev hc
  have htr := Transversal.transversal_of_standing d hst hC
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have h : 1 ≤ j := hst.one_le; omega⟩
  dsimp only [LeafData.S, LeafData.pd] at hC hc hprev htr ⊢
  have hN1 : 1 < N1 := hst.hN1
  have hN : ∀ i : ℕ, 1 ≤ i → N P N1 i ≠ 0 := by
    suffices h : ∀ i : ℕ, 0 < N P N1 (i + 1) from
      fun i hi ↦ by obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩; exact (h i).ne'
    intro i
    induction i with
    | zero => change 0 < N1; linarith
    | succ i ih =>
      change 0 < N P N1 (i + 1) ^ Q P (i + 2)
      exact pow_pos ih _
  have hSb := hst.schedBelow n (Nat.lt_succ_self n)
  have hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    have := hSb.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam := by
    have := hSb.Lam_pos
    dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Lam_succ] at this
  have hlamMax :
      0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax := by
    have := hSb.lamMax_pos; dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_lamMax_succ] at this; exact this.le
  have htimes := hst.hH.times (n + 1) (by omega) (Nat.lt_succ_self (n + 1))
  dsimp only [LeafData.S] at htimes
  have hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have h := htimes.1.le
    rwa [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at h
  have hS := hst.sched
  have hΓ2 :
      0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam := by
    have := hS.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hΛ2 :
      0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam := by
    have := hS.Lam_pos; dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_Lam_succ] at this; exact this.le
  have hchain : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n + 2 →
      (Protocol.readout W P N1 k).tIn i < (Protocol.readout W P N1 k).tIn j := by
    have h := CloseTimes.tIn_lt_tIn_of_lt hst.hH
    dsimp only [LeafData.S] at h
    exact h
  have h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by
    rw [← Bridge.readout_tIn_succ W P N1 k n]
    change Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ _
    rw [← Bridge.readout_tIn_succ W P N1 k 0]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
    · exact (hchain 1 (n + 1) le_rfl (by omega) (Nat.le_succ (n + 1))).le
  have htA : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 →
      (Protocol.readout W P N1 k).tA m < (Protocol.readout W P N1 k).tIn (n + 2) := by
    intro m hm hmn
    have ht := hst.hH.times m hm (show m < n + 1 + 1 by omega)
    dsimp only [LeafData.S] at ht
    obtain ⟨-, h2, h3, h4⟩ := ht
    have h5 : (Protocol.readout W P N1 k).tIn (m + 1) ≤
        (Protocol.readout W P N1 k).tIn (n + 2) := by
      rcases Nat.lt_or_ge (m + 1) (n + 2) with hlt | hge
      · exact (hchain (m + 1) (n + 2) (by omega) hlt le_rfl).le
      · rw [show m + 1 = n + 2 by omega]
    linarith
  have hGam : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k j := by
    intro j hj hjn
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h := (hst.schedBelow i (show i < n + 1 by omega)).Gam_pos
    dsimp only [LeafData.S] at h
    exact h.le
  have hidxL := (hst.idx n ((Nat.lt_succ_self n).trans (Nat.lt_succ_self (n + 1)))).1
  have hidxR := (hst.idx (n + 1) (Nat.lt_succ_self (n + 1))).1
  dsimp only [LeafData.pd] at hidxL hidxR
  have eT0 : (Protocol.readout W P N1 k).tIn (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have eTA : (Protocol.readout W P N1 k).tA (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by rfl
  obtain ⟨etIn2, _, -, etB2, -, etraj2, -⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have htatb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have hbl2 :
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen =
        1 :=
      Skeleton.ReadoutDict.inputs_blendLen W P N1 k (n + 1)
    have hsl2 :
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen =
        1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam :=
      Skeleton.ReadoutDict.inputs_steerLen W P N1 k (n + 1)
    change _ < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam
    rw [hbl2, hsl2]
    have h1 :
        0 < 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
      one_div_pos.2 hΓ2
    have h2 :
        0 ≤
        (1 +
          1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
      div_nonneg (by have := one_div_nonneg.2 hΛ2; linarith) hΓ2.le
    linarith
  have hPB : ∀ j : ℕ, j ≤ n + 2 →
      StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB (n + 2)) j := by
    intro j hj i hi1 hij
    have h1 : (Protocol.readout W P N1 k).tIn i ≤ (Protocol.readout W P N1 k).tIn (n + 2) := by
      rcases Nat.lt_or_ge i (n + 2) with hlt | hge
      · exact (hchain i (n + 2) hi1 hlt le_rfl).le
      · rw [le_antisymm (hij.trans hj) hge]
    have h2 : (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2) := by
      rw [eT0, Bridge.readout_tB_succ]
      exact (tin_lt_ta hC).trans htatb
    exact lt_of_le_of_lt h1 h2
  have hz2 : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn j)
        ((Protocol.readout W P N1 k).tB (n + 2)),
      ((Protocol.readout W P N1 k).zeta j t) 1 ≠ 0 := by
    intro j hj hjn t ht
    have h := ((hc j hj (hPB j hjn)).2 t ht).2.2.2.2.2.2.2.1
    exact (hst.hW.zeta2Lo_pos.trans_le h).ne'
  have hPamp :
      ∀ t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).Pamp (n + 2) t =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).growthAmp
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t := by
    intro t ht
    have hidx := hidxR t ⟨by rw [etIn2]; exact ht.1, by
      rw [Protocol.tIn_succ, etB2]; exact lt_of_le_of_lt ht.2 htatb⟩
    change -((Protocol.readout W P N1 k).Theta (n + 2) t) = _
    have hΘ := Bridge.readout_Theta_eq W P N1 k hidx (Fin.last (n + 1))
    rw [Fin.val_last] at hΘ
    rw [hΘ, etraj2]
    change -(((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta
          (Fin.last (n + 1))) =
      Readings.Pamp
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).virtualGrowth
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)
          (Fin.last (n + 1))
    rw [traj_eq_growth hC ht]
    rfl
  have htarget :
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.target =
      N P N1 (n + 2) ^ (-1 + beta) := by cas
  have hhit :
      (∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tA (n + 2)),
        (Protocol.readout W P N1 k).Pamp (n + 2) t < N P N1 (n + 2) ^ (-1 + beta)) ∧
      (Protocol.readout W P N1 k).Pamp (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) =
        N P N1 (n + 2) ^ (-1 + beta) ∧
      ∃ c : ℝ, 0 < c ∧ HasDerivAt ((Protocol.readout W P N1 k).Pamp (n + 2)) c
        ((Protocol.readout W P N1 k).tA (n + 2)) := by
    refine ⟨fun t ht ↦ ?_, ?_, htr⟩
    · rw [eT0, eTA] at ht
      rw [hPamp t ⟨ht.1, ht.2.le⟩, ← htarget]
      exact hC.before_hit t ht
    · rw [eTA, hPamp _ ⟨(tin_lt_ta hC).le, le_rfl⟩, ← htarget]
      exact hC.hit
  exact GenUpToJ.J_continue W P N1 k n hst.hP hN (hst.noDefaultBelow n (Nat.lt_succ_self n))
    hlamMax hta hΓ hΛ hC hΓ2 hΛ2 h0n hidxL hidxR hchain hz2 hGam htA hhit hprev.junctions

end GenUpToJRec
end StageAux
end Skeleton
end AffineCore
