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
import AffineCore.Skeleton.Framework.StageAux.GenUpToA

/-!
# Exporting clause (a) of Lemma S

We prove `ExportStirringAngleSmoothStatement`, the export leaf that gives clause (a) of Lemma S, the
smoothness of `ψ` and its vanishing up to the first blend, up to the landing time of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

open Set Skeleton.StageAux in
/-- After a generic stage has run, clause (a) of Lemma S holds up to its landing time. -/
theorem ExportStirringAngleSmoothStatement.proof : ExportStirringAngleSmoothStatement := by
  intro d hst _ hC hT hSN hIdx hprev
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have h : 1 ≤ j := hst.one_le; omega⟩
  dsimp only [LeafData.S, LeafData.pd] at hC hprev ⊢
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
    have := hSb.lamMax_pos
    dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_lamMax_succ] at this
    exact this.le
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
    have := hS.Lam_pos
    dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_Lam_succ] at this
    exact this.le
  have h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by
    rw [← Bridge.readout_tIn_succ W P N1 k n]
    change Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ _
    rw [← Bridge.readout_tIn_succ W P N1 k 0]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
    · have h := CloseTimes.tIn_lt_tIn_of_lt hst.hH 1 (n + 1) le_rfl (by omega) (Nat.le_succ (n + 1))
      dsimp only [LeafData.S] at h
      exact h.le
  have hidxL := (hst.idx n ((Nat.lt_succ_self n).trans (Nat.lt_succ_self (n + 1)))).1
  have hidxR := (hst.idx (n + 1) (Nat.lt_succ_self (n + 1))).1
  dsimp only [LeafData.pd] at hidxL hidxR
  exact GenUpToA.a_continue W P N1 k n hst.hP hN (hst.noDefaultBelow n (Nat.lt_succ_self n))
    hlamMax hta hΓ hΛ hC hΓ2 hΛ2 h0n hidxL hidxR hprev.a

end AffineCore.Leaves
