/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Construction.StageAnalysis.ClockStepAux
import AffineCore.Skeleton.Construction.StageAnalysis.ClockStepSigmaAux
import AffineCore.Skeleton.Construction.StageAnalysis.ClockStepOldAux
import AffineCore.Skeleton.Construction.StageAnalysis.ClockStepBracketAux
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.GenUpToWc
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainCoeffs
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The clock step

We prove `ClockStepClosed`: at every stage in standing, given the stage index and family facts, the
gain of Step B, the closure, the root, the steer masses, the landing values and the witness, the
clock step holds at the landing. The layer gradient `A_m` lies in its band around `N_m^β`, the older
gradients are small against it, the new scale `σ_m^2` is positive and just above `A_m`, and the
scales separate, `σ_{m-1} ≤ εs σ_m`.
-/

public section

noncomputable section

namespace AffineCore.StageAnalysis

open Set AffineCore.Construction.StageAnalysis AffineCore.Skeleton.StageAux

/-- Under the standing hypotheses the clock step holds at every stage without default. -/
theorem ClockStepClosed.proof : ClockStepClosed := by
  intro W L P ε εs N1 k hW hL hDom hP _ hε hεle hεs hsmall _ _ hsched m hm hND hHbelow hNDbelow
    hH hidxW hidxB hGexbox hGhit hBbox hS h413 h414 h414m h414s hBgain hcl hroot hSM hLV hWit
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  obtain ⟨_, hΓS, hsS, _, _, hordK⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have htIB : S.tIn (n + 2) ≤ S.tB (n + 2) := by linarith
  have htIBlt : S.tIn (n + 2) < S.tB (n + 2) := by linarith
  have hHH := hH.1
  have hclk : SchedClockLaw W P N1 S.sigma (n + 1) :=
    ⟨hHH.sigma_zero, fun j hj hjm ↦
      ⟨hHH.sigma_pos j (by omega), (hHH.clock_all j hj (by omega)).1,
        (hHH.clock_all j hj (by omega)).2⟩⟩
  obtain ⟨_, -, hS3, hS4, -, -, hS7, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclk
  have hNgt : 1 < N P N1 (n + 2) := sched_S15.one_lt_N hS15 (by omega) le_rfl
  have hN : 0 < N P N1 (n + 2) := lt_trans zero_lt_one hNgt
  have hNb : 0 ≤ N P N1 (n + 2) ^ beta := (Real.rpow_pos_of_pos hN _).le
  have hcSig : 0 < W.cSig := Real.exp_pos _
  have hεh := hsmall.epss_le_half
  obtain ⟨hland, hOmPrev, hρ, hϑ, hPgrp⟩ := hLV
  have htBW : S.tB (n + 2) ∈ S.Wwin (n + 2) := ⟨htIB, le_rfl⟩
  have hζ2 : 1 - L.kZeta2 * εs ≤ (S.zeta (n + 2) (S.tB (n + 2))) 1 := (hϑ.2.2 _ htBW).2.2
  have hζne : S.zeta (n + 2) (S.tB (n + 2)) ≠ 0 := by
    intro h0
    have h1 := hsmall.zeta2_pos
    rw [h0] at hζ2
    simp at hζ2
    linarith
  have hk2 := ClockStepAux.cs_ampLand S P W L N1 εs (m := n + 2) (by omega) hN hεs.le
    hL.kRhoLand_pos.le hL.kGain_pos.le hDom.kAmpLand_dom hζne hρ
    ⟨hPgrp.2.2.2.2.1, hPgrp.2.2.2.2.2⟩
  have hfloor : W.cSig * N P N1 (n + 2) ^ beta ≤ S.Aamp P N1 (n + 2) (S.tB (n + 2)) :=
    (mul_le_mul_of_nonneg_right hsmall.clock_window.1 hNb).trans hk2.1
  have hApos : 0 < S.Aamp P N1 (n + 2) (S.tB (n + 2)) :=
    lt_of_lt_of_le (mul_pos hcSig (Real.rpow_pos_of_pos hN _)) hfloor
  have hlam := ClockStepSigmaAux.css_rootItem_lam_mem hroot
  have hAt := ClockStepSigmaAux.css_rootItem_familyAtLam hroot
  have hidxIn := HypHTransport.stageIndex_tIn_of_hypH W L P ε εs N1 k hH htIBlt
  have h1In := HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hHR : hypH W L P ε εs N1 k R (n + 2) :=
    HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) (S.lam (n + 2))
      hidxIn h1In hH
  have hbootR := ClockStepSigmaAux.css_closure_bootB hcl hlam
  have hND' : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) := hND
  have hJ := ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall hsched hND' hH hHR hcl
    hroot (hGhit (S.lam (n + 2)) hlam)
  have h413R := h413 (S.lam (n + 2)) hlam (S.tB (n + 2))
  have h413a := h413R.1 hm hJ hHR hbootR (S.tB (n + 2)) ⟨htIB, le_rfl⟩
  have h413d := h413R.2.2.2 hm hJ hHR hbootR (S.tB (n + 2)) ⟨htIB, le_rfl⟩
  have hσpos : ∀ i : ℕ, 1 ≤ i → i ≤ n + 2 - 1 → 0 < S.sigma i := fun i _ hi ↦
    hHH.sigma_pos i (by omega)
  have hAold := ClockStepOldAux.cso_oldAmps_of_member W L P N1 k hm hεle hsmall hAt htIB hσpos
    (fun j hj hjm ↦ (h413d.2.2.1 j hj hjm).2.2.2) h413d.2.2.2.2.2.2.1
  have hsep : ∀ i : ℕ, i + 2 ≤ n + 2 → S.sigma i ≤ εs * S.sigma (i + 1) := by
    intro i hi
    have h := (hHH.clock_sep (i + 1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel] at h
    exact h
  have hkOld : 2 ≤ L.kOldAmp := le_trans (by norm_num) hDom.kOldAmp_dom
  have hk3 := ClockStepAux.cs_oldSum S P W N1 εs hm hεs.le hεh hkOld
    (fun i hi ↦ (hHH.sigma_pos i (by omega)).le) hsep (hS7.2.1 hm) hAold
    (hclk.2 (n + 1) (by omega) le_rfl).2.2
    (hS7.1 (n + 2) (by omega) le_rfl) (le_of_lt (mul_pos hcSig
      (Real.rpow_pos_of_pos hN _))) hfloor
  have hone : S.vartheta 1 (S.tB (n + 2)) = P.sStar := by
    obtain ⟨H, -, -, -, -⟩ := ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
    have hlam' : S.lam (n + 2) ∈ Icc 0
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
      have h := hlam
      rw [Skeleton.ReadoutDict.readout_lamMax_succ] at h
      exact h
    have hsolR := RunGlue.solvesOn_family H hND' hlam'
    refine ClockStepOldAux.cso_vartheta_one_tb W P N1 k (n := n + 1) hsolR ?_ hAt htIB
      (InitGrowth.vartheta_one_at_tIn hHH)
    intro t ht
    have ht' : t ∈ Icc (R.tIn (n + 2)) (S.tB (n + 2)) := by
      rw [← Bridge.readout_tIn_succ W P N1 k (n + 1), ← Bridge.readout_tB_succ W P N1 k (n + 1)]
        at ht
      exact ht
    have h16 := ((hbootR.2 t ht').2.1 1 le_rfl (by omega)).2.2
    linarith
  have hk1 := ClockStepOldAux.cso_k1_of_member W L P N1 k hm hW hL hDom hP hε hεle hεs hsmall hAt
    htIB (fun q hq hqm ↦ (hS3.1 q hq hqm).1.le) h413a.2.1 h413a.2.2.1 hϑ.2.2 hone
    (fun l hl hlm ↦ (hS3.1 l hl hlm).2.2.2.2.2.1)
    (ClockStepAux.cs_tilt_tail_le hS4 (by norm_num) hm le_rfl)
  have hσdef := ClockStepSigmaAux.css_sigma_sq_eq' W P N1 k (m := n + 2) (by omega)
    (show (1 : ℝ) ≤ S.tB (n + 2) from h1In.trans htIB) hidxB
    (ClockStepSigmaAux.css_hsign_of (by omega) hsmall.zeta2_pos htIB hcl hroot
      ⟨hland, hOmPrev, hρ, hϑ, hPgrp⟩)
  have hσ0 : 0 ≤ S.sigma (n + 2) := ClockStepSigmaAux.css_sigma_succ_nonneg W P N1 k (n + 1)
  have hrampTop : S.ramp P N1 k (n + 2) (S.tB (n + 2)) = 1 :=
    GenUpToWc.ramp_eq_one_of_le hP N1 k S (by omega) hΓS (by linarith)
  have hθ0 : S.thetaPair 0 (n + 2) (S.tB (n + 2)) ≤ Real.pi / 2 := by
    refine hk1.2.trans ?_
    have h1 := hsmall.theta0_eps
    have h2 : ε ≤ 1 / 4 := le_trans hεle ((min_le_left _ _).trans (min_le_left _ _))
    have h3 := hP.sStar_lt_one
    have h4 := hP.sStar_pos
    have h5 : (1 + L.kTheta0 * εs) * P.sStar ≤ (1 + 1 / 4) * 1 :=
      mul_le_mul (by linarith) h3.le h4.le (by linarith)
    linarith [Real.pi_gt_three]
  have hAold0 : ∀ i : ℕ, i < n + 2 → 0 ≤ S.Aamp P N1 i (S.tB (n + 2)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hi1
    · subst h0; unfold SkeletonReadout.Aamp; rw [ite_eq_left rfl]; linarith [hP.one_le_A0]
    · unfold SkeletonReadout.Aamp; rw [ite_eq_right (by omega)]
      have hNi : 0 ≤ N P N1 i := (lt_trans zero_lt_one (sched_S15.one_lt_N hS15 hi1 (by omega))).le
      have hPi : 0 < S.Pamp i (S.tB (n + 2)) := by
        have h := (h413d.2.1 i hi1 (by omega)).2.2.2.1
        have e : R.Pamp i (S.tB (n + 2)) = S.Pamp i (S.tB (n + 2)) := by
          change -R.Theta i (S.tB (n + 2)) = -S.Theta i (S.tB (n + 2))
          rw [(hAt.2 _ ⟨htIB, le_rfl⟩).2 i hi1 (by omega) |>.2.2.2.2.1]
        rw [← e]; exact h
      exact mul_nonneg (mul_nonneg hNi (norm_nonneg _)) hPi.le
  have hk4 := ClockStepBracketAux.csb_clock_bracket S P L N1 εs k (m := n + 2) hεs.le
    hσdef hσ0 (fun j _ ↦ OldStrainCoeffsStatement.ramp_mem hP S N1 k j _) hrampTop hk1.1
      hθ0 hAold0 hApos
    hk3 hDom.kClock_domOld
  have hKcl : 0 ≤ L.kClock * εs := (mul_pos hL.kClock_pos hεs).le
  obtain ⟨hlo, hhi⟩ := ClockStepSigmaAux.css_clock_window hNb hk2.1 hk2.2 hk4.2.2.1 hk4.2.2.2.1
    hKcl hsmall.clock_window.1 hsmall.clock_window.2
  have hclkm : SchedClockLaw W P N1 S.sigma (n + 2) :=
    ClockStepSigmaAux.css_clockLaw_succ (m := n + 2) (by omega) hclk hk4.2.1 hlo hhi
  have hk5 := ClockStepSigmaAux.css_k5 (m := n + 2) (by omega) hsched hclkm hsmall.epss_le_eps
  exact ⟨hk1.1, hk1.2, hk2, hk3, hk4, hk5⟩

end AffineCore.StageAnalysis
