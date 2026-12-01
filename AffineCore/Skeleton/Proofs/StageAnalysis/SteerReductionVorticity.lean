/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.SteerReductionVorticity
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.ReadoutDict

/-!
# Lemma 4.14 (M2), the law for the normalized vorticity below

We prove `SteerReductionVorticityStatement`. Under the hypotheses of Lemma 4.14, the read-off
normalized vorticity `W` of the layer below and the coefficients `c2`, `c3`, `d2`, `d3` are
continuous, `W` obeys the law (M2) with the first steer profile before clock one and with the kick
profile after it, and `|c2 - 1|`, `|c3 - 1|`, `|d2|`, `|d3|` are at most `kRed εs`. The proof builds
the solution of the stage field with the given kick, collects `SteerClosedFacts.SteerFacts` and the
letter facts of `SteerReductionVorticity.letters`, and concludes with
`SteerReductionVorticity.of_instance`.
-/

public section

noncomputable section

open Set Real

namespace AffineCore.StageAnalysis

open AffineCore.Skeleton.StageAux in
/-- Part `M2` of Lemma 4.14 holds along every member of the kick family. Unlike the proofs of `M1`,
`M3` and `M4`, this one takes no other leaf as input. -/
theorem SteerReductionVorticityStatement.proof : SteerReductionVorticityStatement := by
  intro W L P ε εs N1 k hW hL hD hP hC _hε _hε' hεs hSm _hk hSF m lam t' hND hyp
  have h2m : 2 ≤ m := hyp.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set pd := Protocol.protocolData W.CS P N1 k
  have hND' : NoDefaultRuns pd.pr pd.th (Protocol.Readout.stageSetup pd n) := hND
  obtain ⟨-, -, hH, hB, hBJ, ht1, ht2, -, hl0, hl1, -, hchi, -⟩ := id hyp
  obtain ⟨hCφ, hCϑ, hcLam, hH2, hη, hη₂, hη1, hη₂0, hkK0, hkA0, hkE0⟩ :=
    SteerReductionVorticity.letters W L P hW hL hP hC
  have hHH := hH.1
  have hσS : S.sigma = (Protocol.readout W P N1 k).sigma := rfl
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma n := by
    refine ⟨?_, fun j hj1 hjn ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hσS]; exact hHH.sigma_zero
    · rw [← hσS]; exact hHH.sigma_pos j (by omega)
    · have := (hHH.clock_all j hj1 (by omega)).1; rw [← hσS]; exact this
    · have := (hHH.clock_all j hj1 (by omega)).2; rw [← hσS]; exact this
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hSF (n + 1) hclk
  obtain ⟨hs0, hs, hϖeq, hϖ, -⟩ := hS3.1 (n + 1) h2m le_rfl
  have hL : 0 < logGain P N1 k (n + 1) := (hS5.1 (n + 1) (by omega) le_rfl).1
  have hϖ0 : 0 ≤ S.varpi P N1 k (n + 1) := by
    have h : S.varpi P N1 k (n + 1) = logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1) := hϖeq
    rw [h]
    exact mul_nonneg hL.le (le_of_lt hs0)
  have hN1 : N P N1 1 ≠ 0 := by
    intro h0
    have h := (hS5.1 1 le_rfl (by omega)).1
    unfold logGain at h
    rw [h0, Real.log_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hs' : S.sTilt P N1 k (n + 1) ≤ εs := hs
  have hsTilt : 0 < Real.sin (S.sTilt P N1 k (n + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three, hSm.epss_le_half])
  have hGamS : 0 < S.Gam P N1 k (n + 1) := by
    have : S.Gam P N1 k (n + 1) = S.sigma n * Real.sin (S.sTilt P N1 k (n + 1)) := by rfl
    rw [this]; exact mul_pos (hHH.sigma_pos n (Nat.lt_succ_self n)) hsTilt
  have hΓ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd n).Gam
    rw [← Skeleton.ReadoutDict.readout_Gam_succ]; exact hGamS.le
  have hLamS : 0 < SkeletonReadout.Lam P N1 k (n + 1) := by
    unfold SkeletonReadout.Lam steerRate; rw [ite_eq_right (by omega)]; exact hL
  have hΛ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Lam := hLamS.le
  have hbl' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.blendLen /
      (Protocol.Readout.stageSetup pd n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd n).blendLen / (Protocol.Readout.inputs pd n).Gam
    rw [Skeleton.ReadoutDict.inputs_blendLen]; exact div_nonneg zero_le_one hΓ'
  have Hreg := ReadoutAlong.regularInputs_protocolData W hP N1 k n
    (SteerClosedFacts.N_ne_zero_of_one hN1) hΓ' hΛ' hbl'
  have hlam : lam ∈ Icc 0 (Protocol.Readout.stageSetup pd n).inp.lamMax := by
    refine ⟨hl0, ?_⟩
    change lam ≤ (Protocol.Readout.inputs pd n).lamMax
    rw [← Skeleton.ReadoutDict.readout_lamMax_succ]; exact hl1
  have hsol := ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt Hreg lam _ _)
      (hND'.2.2.2 lam hlam)
  have hχ : 0 < chiOne S (n + 1) := by
    have h := hchi.1
    simp only [Window.relTol] at h
    have := hSm.halfChi1
    linarith
  have F : SteerClosedFacts.SteerFacts W P εs N1 k n lam t' :=
    SteerClosedFacts.facts_of_solves hW hP hSm hSF (by omega) hsol hH hB hBJ ht1 ht2 hl0 hl1 hχ
  have htin : S.tIn (n + 1) ≤ S.tOne (n + 1) := by
    rw [F.tIn_eq, F.tOne_eq]; exact F.tIn_le_tOne
  have hlo : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ S.tOne (n + 1) := by
    rw [F.tOne_eq]; exact F.tIn_le_tOne
  exact SteerReductionVorticity.of_instance W L P ε εs N1 k hn lam t' hCφ hCϑ hcLam hH2 hη hη₂ hη1
    hη₂0 hkK0 hkA0 hkE0 hSm.epss_le_half hSm.halfKappa hSm.epsA_one hD.kRed_dom_c2 hD.kRed_dom_c3
    hD.kRed_dom_d3 hD.kRed_dom_d2 hs0 hs hϖ0 hϖ F.sol htin F.Gam_pos F.Lam_pos hyp

end AffineCore.StageAnalysis
