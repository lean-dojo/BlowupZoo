/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.ReadoutRun
import AffineCore.Gauge.Proofs.AmplitudeStep
import AffineCore.Gauge.Proofs.AngleGapStep
import AffineCore.Gauge.Proofs.CovectorLengthStep
import AffineCore.Gauge.Proofs.CovectorLogStep
import AffineCore.Gauge.Proofs.EffectiveGradientStep
import AffineCore.Gauge.Proofs.GradientAmplitudeStep
import AffineCore.Gauge.Proofs.PairAngleStep
import AffineCore.Gauge.Proofs.StirringAngleStep
import AffineCore.Gauge.Proofs.TiltStep
import AffineCore.Gauge.Proofs.TopPairStep
import AffineCore.Gauge.Proofs.VorticityStep
import AffineCore.Gauge.Proofs.TimeRegularity.AngleForm
import AffineCore.Gauge.Proofs.TimeRegularity.OrderZeroSizes
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed

/-!
# Proposition 4.11, assembled

Proposition 4.11: for valid windows and letters, an admissible compatible design and profile bounds
there are master constants `C` with `C 0 = 1`, increasing, such that for small `ε` and large `N₁`
every readout in standing satisfies the size bounds and every ladder row of the table to every order
(`LadderBoundsStatement.proof`). The constants are the master sequence of the step functions `Φ`,
the order zero case is `SizesClosed`, and the induction step is the eleven step proofs of the rows
(`p411_stepLeaves`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore.TimeRegularity

open Ladders MasterRun

namespace LadderBoundsStatement

/-- For valid windows and an admissible compatible design, `Λ₁ ≥ 1`. -/
private theorem p411_one_le_Lambda1 {W : StageWindows} {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible) (hC : P.Compatible W) : 1 ≤ P.Lambda1 := by
  have h1 := hW.vbar_gt
  have h2 := hC.vbar_lt_cLam
  have h3 := hC.Lambda1_ge
  have h4 := hP.one_le_H2
  nlinarith

/-- A threshold beyond which the schedule facts hold at `ε` and at `ε/4` for every admissible `k`
and scales `σ`. -/
private theorem p411_sched_thresholds {W : StageWindows}
    {P : DesignParams} (hW : W.Valid) (hP : P.Admissible) (ε : ℝ) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → 0 < ε → ε ≤ 1 / 4 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ sig : ℕ → ℝ, ScheduleFacts W P ε N1 k sig ∧ ScheduleFacts W P (ε / 4) N1 k sig := by
  classical
  by_cases hε : 0 < ε ∧ ε ≤ 1 / 4
  · obtain ⟨N₁, hN₁⟩ := ScheduleFactsClosed.proof W hW P hP ε hε.1 (by linarith [hε.2])
    obtain ⟨N₂, hN₂⟩ :=
      ScheduleFactsClosed.proof W hW P hP (ε / 4) (by linarith [hε.1]) (by linarith [hε.2])
    exact ⟨max N₁ N₂, fun N1 hN1 _ _ k hk sig ↦
      ⟨hN₁ N1 ((le_max_left _ _).trans hN1) k hk sig,
        hN₂ N1 ((le_max_right _ _).trans hN1) k hk sig⟩⟩
  · exact ⟨0, fun N1 _ h1 h2 ↦ absurd ⟨h1, h2⟩ hε⟩

/-- The step functions `Φ` do not depend on `ε`. -/
private theorem p411_Phi_eps (ν : CSeq) (W : StageWindows) (A : Letters) (P : DesignParams)
    (ε : ℝ) :
    MasterPhi.Phi ⟨ν, W, A, P, ε⟩ = MasterPhi.Phi ⟨ν, W, A, P, 0⟩ := rfl

/-- The eleven induction steps of the rows, for every run. -/
private theorem p411_stepLeaves (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ) :
    StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n where
  v1 := AngleGapStepStatement.proof run H C n
  v2rho := CovectorLogStepStatement.proof run H C n
  v2zeta := CovectorLengthStepStatement.proof run H C n
  v3 := VorticityStepStatement.proof run H C n
  v4 := AmplitudeStepStatement.proof run H C n
  v5 := TiltStepStatement.proof run H C n
  v6 := TopPairStepStatement.proof run H C n
  v7theta := PairAngleStepStatement.proof run H C n
  v7A := GradientAmplitudeStepStatement.proof run H C n
  v7G := EffectiveGradientStepStatement.proof run H C n
  v7psi := StirringAngleStepStatement.proof run H C n

end LadderBoundsStatement

open TimeRegularity.LadderBoundsStatement in
/-- Proposition 4.11: master constants `C` with `C 0 = 1`, increasing, such that for small `ε` and
large `N₁` every readout in standing satisfies the size bounds and every ladder row to every
order. -/
theorem LadderBoundsStatement.proof : LadderBoundsStatement := by
  intro W A P B hW hA hP hC hB
  have hmp := master_props (MasterPhi.Phi ⟨nuOf B, W, A, P, 0⟩)
  refine ⟨master (MasterPhi.Phi ⟨nuOf B, W, A, P, 0⟩), ⟨hmp.2.2, hmp.1, hmp.2.1⟩, ?_⟩
  intro ε _ hE
  obtain ⟨Nz, hNz⟩ := SizesClosed.proof W P B ε hW hP hC hB
  obtain ⟨Ns, hNs⟩ := p411_sched_thresholds hW hP ε
  refine ⟨max 1 (max Nz Ns), fun N1 hN1 k S h ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ N1 := (le_max_left _ _).trans hN1
  have hz : Nz ≤ N1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN1
  have hs : Ns ≤ N1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN1
  have hε4 : ε ≤ 1 / 4 := h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hZ := hNz N1 hz k S h
  obtain ⟨hsched, hsched4⟩ := hNs N1 hs h.eps_pos hε4 k h.kAdmissible S.sigma
  have hgauge : ε * letterGauge W A P ^ 8 ≤ 1 := hE.2
  have H := facts_of_std h hA h1 (AngleFormStatement.proof W P B ε N1 k S h) hsched hsched4
    (p411_one_le_Lambda1 hW hP hC) hgauge
  have hΦ : MasterPhi.Phi (ofReadout W A P B ε N1 k S).phiEnv =
      MasterPhi.Phi ⟨nuOf B, W, A, P, 0⟩ :=
    p411_Phi_eps _ _ _ _ _
  have hall := MasterRun.master (ofReadout W A P B ε N1 k S) H _
    (MasterPhi.Phi_indexLocal _)
    (p411_stepLeaves _ H)
    (rowsHold_zero H h.facts hε4 hZ _)
  rw [hΦ] at hall
  intro n
  exact ⟨⟨hmp.1, fun i j hij _ ↦ hmp.2.1 hij⟩, hZ, (rowsHold_iff_rowsAt H _ n).mp (hall n)⟩

end AffineCore.TimeRegularity
