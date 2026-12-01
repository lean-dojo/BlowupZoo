/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Statement.StageAnalysis.ModelLinks
public import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import CAS.ExactTactic

/-!
# Facts about the steer of a family member

At stage `n` with `n + 1 ≥ 2` layers, a member of the landing family with kick `lam` is followed on
the readout up to a time `t'` of its steer. `SteerSchedFacts` collects what the schedule gives
there: the member solves the stage field, the times line up with the protocol times, the rates,
tilts and clocks are positive and small, `tB = tOne + (1 + 1/Lam) / Γ`, `lamMax = cLam Lam sin s`
and `Γ = σ sin s`. `SteerFactsCore` adds the positive chart length `chiOne` and positive vertical
covector components, and `SteerFacts` both together with the length bound of the stage.
`facts_of_hyp` and `facts_of_hypRuns` derive `SteerFacts` from the hypotheses of Lemma 4.14.

The second half reads the reduced model of Lemma 4.14 back on the readout. The clock
`τ = Γ (t - tOne)` and the model variables `W` and `logP` match `Omega / σ` and `log Pamp`, and
`SteerFacts.reducedEqs` shows that the model `steerSystemOf` solves its reduced equations. The model
windows then give the landing windows of the readout: `landing_W_window` for the vorticity of the
previous layer at the root, `rho_steer_window` and `chi_dip_window` for the length of the top
covector, `landing_gain_window` for the gain of the top amplitude, all collected at `tB` in
`steer_landing_windows_at_lam`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerClosedFacts

open SkeletonReadout AffineCore.StageAnalysis

/-- The schedule facts of the steer of a family member with kick `lam` up to `t'`: the member solves
the stage field at `lam` on `[tin, tb]`, `tIn ≤ tOne ≤ t' ≤ tB`, the readout times equal the
protocol times, the clock, tilt, growth and steering rates are positive, the tilts are at most `1/2`
and `εs`, `1/Lam ≤ εs`, `tB = tOne + (1 + 1/Lam) / Γ`, `lamMax = cLam Lam sin s`,
`lam ∈ [0, lamMax]`, the inputs are regular and `Γ = σ sin s`. -/
structure SteerSchedFacts (W : StageWindows) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (lam t' : ℝ) : Prop where
  /-- The protocol stage-n family at kick lam solves its field in the admissible state set from
  entry to its full steer endpoint. -/
  sol : ODE.SolvesOn
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
      (Protocol.protocolData W.CS P N1 k).th)
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
  /-- Protocol stage n starts no later than its start of steer. -/
  tIn_le_tOne : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
    Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  /-- The observation time t′ is no earlier than protocol stage n start of steer. -/
  tOne_le : Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ≤ t'
  /-- The observation time t′ is no later than protocol stage n end of steer. -/
  le_tB : t' ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout time tOne(n+1) agrees with protocol stage n start of steer. -/
  tOne_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
    Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout time tB(n+1) agrees with protocol stage n end of steer. -/
  tB_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
    Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout entry time tIn(n+1) agrees with protocol stage n entry time. -/
  tIn_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n
  /-- The family gradient scale σ_n below readout stage n+1 is positive. -/
  sigma_pos : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma n
  /-- The sine of the family planting tilt s_{n+1} is positive. -/
  sinTilt_pos : 0 < sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
  /-- The family growth-clock rate Γ_{n+1} is positive. -/
  Gam_pos : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1)
  /-- The steering-clock rate Λ_{n+1} is positive. -/
  Lam_pos : 0 < SkeletonReadout.Lam P N1 k (n + 1)
  /-- Every frequency N_j with j ≥ 1 is nonzero. -/
  N_ne : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0
  /-- The kick lam lies in the protocol stage-n interval [0, lamMax]. -/
  lam_mem : lam ∈ Icc 0
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax
  /-- The family planting tilt s_{n+1} is positive. -/
  sTilt_pos : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1)
  /-- The family planting tilt s_{n+1} is at most 1/2. -/
  sTilt_le : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) ≤ 1 / 2
  /-- For 2 ≤ j ≤ n+1, each family planting tilt s_j is at most εs. -/
  sTilt_le_epsS : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 →
    (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k j ≤ εs
  /-- For 2 ≤ j ≤ n+1, every family planting tilt s_j is positive. -/
  sTilt_pos_all : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 →
    0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k j
  /-- Every family gradient scale σ_j with j < n+1 is positive. -/
  sigma_pos_all : ∀ j : ℕ, j < n + 1 → 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma j
  /-- The inverse steering rate Λ_{n+1}⁻¹ is at most εs. -/
  Lam_inv_le : (SkeletonReadout.Lam P N1 k (n + 1))⁻¹ ≤ εs
  /-- The family steer duration is exactly (1+Λ_{n+1}⁻¹)/Γ_{n+1}. -/
  tB_eq_tOne : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
    (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) +
      (1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹) /
        (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1)
  /-- The family maximum kick at readout stage n+1 is cLam Λ_{n+1} sin s_{n+1}. -/
  lamMax_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1) =
    P.cLam * SkeletonReadout.Lam P N1 k (n + 1) *
      sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
  /-- The kick lam is at most the family maximum kick at readout stage n+1. -/
  lam_le_lamMax : lam ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1)
  /-- Protocol stage n has the weak time ordering tIn ≤ tA ≤ tOne ≤ tB. -/
  tA_chain : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ∧
    Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ≤
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ∧
    Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- Protocol stage n has strictly positive steer duration. -/
  tOne_lt_tB : Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n <
    Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- The stage profiles are regular, thresholds and clock rates are nonnegative, frequencies
  are nonzero and the blend duration is nonnegative. -/
  regular : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
    (Protocol.protocolData W.CS P N1 k).th
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n)
  /-- The family growth-clock rate Γ_{n+1} equals σ_n sin s_{n+1}. -/
  Gam_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) =
    (Protocol.familyReadout W P N1 k (n + 1) lam).sigma n *
      sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)

/-- The core facts of the steer of a family member up to `t'`: the solution, the time identities and
positive rates of `SteerSchedFacts`, with `chiOne > 0` and positive vertical components of the
covectors of the old layers on `[tIn, t']`. -/
structure SteerFactsCore (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam t' : ℝ) : Prop where
  /-- The protocol stage-n family at kick lam solves its field in the admissible state set from
  entry to its full steer endpoint. -/
  sol : ODE.SolvesOn
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
      (Protocol.protocolData W.CS P N1 k).th)
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
  /-- Protocol stage n starts no later than its start of steer. -/
  tIn_le_tOne : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
    Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  /-- The observation time t′ is no earlier than protocol stage n start of steer. -/
  tOne_le : Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ≤ t'
  /-- The observation time t′ is no later than protocol stage n end of steer. -/
  le_tB : t' ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout time tOne(n+1) agrees with protocol stage n start of steer. -/
  tOne_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) =
    Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout time tB(n+1) agrees with protocol stage n end of steer. -/
  tB_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
    Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n
  /-- Family readout entry time tIn(n+1) agrees with protocol stage n entry time. -/
  tIn_eq : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n
  /-- The family gradient scale σ_n below readout stage n+1 is positive. -/
  sigma_pos : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sigma n
  /-- The sine of the family planting tilt s_{n+1} is positive. -/
  sinTilt_pos : 0 < sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
  /-- The family growth-clock rate Γ_{n+1} is positive. -/
  Gam_pos : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1)
  /-- The steering-clock rate Λ_{n+1} is positive. -/
  Lam_pos : 0 < SkeletonReadout.Lam P N1 k (n + 1)
  /-- Every frequency N_j with j ≥ 1 is nonzero. -/
  N_ne : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0
  /-- The newest family covector has positive norm at the start of steer. -/
  chiOne_pos : 0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
  /-- On [protocol tIn n, t′], each older family covector 1 ≤ j ≤ n has positive vertical
  component. -/
  chart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n) t',
    ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta j t) 1

/-- All facts of the steer of a family member up to `t'`: the core facts, the schedule facts, and
the length bound `t' - tIn ≤ CS / σ`. -/
structure SteerFacts (W : StageWindows) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam t' : ℝ) : Prop extends SteerFactsCore W P N1 k n lam t',
      SteerSchedFacts W P εs N1 k n lam t' where
  /-- The steer ends within the stage length allowed by the window `CS`. -/
  len_le : t' - (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤
    W.CS / (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 2)

/-- The full steering facts imply the steering schedule facts. -/
add_decl_doc AffineCore.Skeleton.StageAux.SteerClosedFacts.SteerFacts.toSteerSchedFacts

/-- If the first frequency is nonzero, every frequency `N_j` with `j ≥ 1` is nonzero. -/
theorem N_ne_zero_of_one {P : DesignParams} {N1 : ℝ} (h : N P N1 1 ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0 := by
  intro j hj
  induction j with
  | zero => exact absurd hj (by omega)
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact h
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      change N P N1 (i' + 1) ^ Q P (i' + 2) ≠ 0
      exact pow_ne_zero _ (ih (by omega))

/-- The schedule facts of a steer stage, given a solution of the stage system whenever its
inputs are regular and the steer parameter is admissible. -/
private theorem facts_sched_of_regular {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (h2m : 2 ≤ n + 1)
    (hsol : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n) →
      lam ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax →
      ODE.SolvesOn
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
          (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
    (ht1 : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤ t')
    (ht2 : t' ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))
    (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1))
    : SteerSchedFacts W P εs N1 k n lam t' := by
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set pd := Protocol.protocolData W.CS P N1 k
  have hHH := hH.1
  have hσpos : ∀ j : ℕ, j < n + 1 → 0 < S.sigma j := hHH.sigma_pos
  have hσ : 0 < S.sigma n := hσpos n (Nat.lt_succ_self n)
  have hσS : S.sigma = (Protocol.readout W P N1 k).sigma := rfl
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma n := by
    refine ⟨?_, fun j hj1 hjn ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hσS]; exact hHH.sigma_zero
    · rw [← hσS]; exact hσpos j (by omega)
    · have := (hHH.clock_all j hj1 (by omega)).1; rw [← hσS]; exact this
    · have := (hHH.clock_all j hj1 (by omega)).2; rw [← hσS]; exact this
  have hSF := hsched (n + 1) hclk
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hSF
  have hs : 0 < S.sTilt P N1 k (n + 1) ∧ S.sTilt P N1 k (n + 1) ≤ εs := by
    have h := hS3.1 (n + 1) h2m le_rfl
    exact ⟨h.1, h.2.1⟩
  have hs2 : S.sTilt P N1 k (n + 1) ≤ 1 / 2 := hs.2.trans hsmall.epss_le_half
  have hsin : 0 < sinTilt P N1 k S (n + 1) := by
    unfold sinTilt
    exact Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_gt_three])
  have hGam : S.Gam P N1 k (n + 1) = S.sigma n * sinTilt P N1 k S (n + 1) := by rfl
  have hGam0 : 0 < S.Gam P N1 k (n + 1) := by rw [hGam]; exact mul_pos hσ hsin
  have hL5 := hS5.1 (n + 1) (by omega) le_rfl
  have hLam : 0 < SkeletonReadout.Lam P N1 k (n + 1) := by
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact hL5.1
  have hN1 : N P N1 1 ≠ 0 := by
    intro h0
    have h := (hS5.1 1 le_rfl (by omega)).1
    unfold logGain at h
    rw [h0, Real.log_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hN := N_ne_zero_of_one hN1
  have hinpGam : (Protocol.Readout.inputs pd n).Gam = S.Gam P N1 k (n + 1) :=
    (ReadoutDict.readout_Gam_succ W P N1 k n).symm
  have hinpLam : (Protocol.Readout.inputs pd n).Lam = SkeletonReadout.Lam P N1 k (n + 1) :=
    (ReadoutDict.readout_Lam_succ W P N1 k n).symm
  have hinpMax : (Protocol.Readout.inputs pd n).lamMax = S.lamMax P N1 k (n + 1) :=
    (ReadoutDict.readout_lamMax_succ W P N1 k n).symm
  have hinpBl : (Protocol.Readout.inputs pd n).blendLen = 1 := by rfl
  have hinpSt : (Protocol.Readout.inputs pd n).steerLen =
      1 + 1 / steerRate P (n + 1) (logGain P N1 k (n + 1)) := by rfl
  have hinpHor : (Protocol.Readout.inputs pd n).horizon =
      W.CS / (Protocol.readout W P N1 k).sigma (n - 1) := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    change (if n + 1 ≤ 1 then _ else _) = _
    rw [ite_eq_right (by omega)]
  have hΓ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd n).Gam
    rw [hinpGam]; exact hGam0.le
  have hΛ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Lam := by
    change 0 ≤ (Protocol.Readout.inputs pd n).Lam
    rw [hinpLam]; exact hLam.le
  have hbl' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.blendLen /
      (Protocol.Readout.stageSetup pd n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd n).blendLen / (Protocol.Readout.inputs pd n).Gam
    rw [hinpBl, hinpGam]; exact div_nonneg zero_le_one hGam0.le
  have hst' : 0 ≤ (Protocol.Readout.inputs pd n).steerLen / (Protocol.Readout.inputs pd n).Gam := by
    rw [hinpSt, hinpGam]
    have : 0 < steerRate P (n + 1) (logGain P N1 k (n + 1)) := hLam
    positivity
  have hhor' : 0 ≤ (Protocol.Readout.inputs pd n).horizon := by
    rw [hinpHor]
    have h1 : 0 < (Protocol.readout W P N1 k).sigma (n - 1) := by
      rw [← hσS]; exact hσpos (n - 1) (by omega)
    exact div_nonneg (by linarith [hW.CS_gt]) h1.le
  have hlam : lam ∈ Icc 0 (Protocol.Readout.stageSetup pd n).inp.lamMax := by
    refine ⟨hl0, ?_⟩
    change lam ≤ (Protocol.Readout.inputs pd n).lamMax
    rw [hinpMax]; exact hl1
  have hreg := ReadoutAlong.regularInputs_protocolData W hP N1 k n hN hΓ' hΛ' hbl'
  have hwin := Bridge.tIn_le_tB pd n hhor' (by rw [hinpBl, hinpGam]; positivity) hst'
  have htOne : S.tOne (n + 1) = Protocol.Readout.tOne pd n := by rfl
  have htB : S.tB (n + 1) = Protocol.Readout.tB pd n := by rfl
  have htIn : S.tIn (n + 1) = Protocol.Readout.tIn pd n :=
    ReadoutAlong.familyReadout_tIn_succ W P N1 k (n + 1) lam n
  exact
    { sol := hsol hreg hlam
      lam_mem := hlam
      tIn_le_tOne := hwin.1.trans hwin.2.1
      tOne_le := by rw [← htOne]; exact ht1
      le_tB := by rw [← htB]; exact ht2
      tOne_eq := htOne
      tB_eq := htB
      tIn_eq := htIn
      sigma_pos := hσ
      sTilt_pos := hs.1
      sTilt_le := hs2
      sTilt_le_epsS := fun j hj2 hjn ↦ (hS3.1 j hj2 hjn).2.1
      sTilt_pos_all := fun j hj2 hjn ↦ (hS3.1 j hj2 hjn).1
      sigma_pos_all := hσpos
      tB_eq_tOne := by
        rw [htB, htOne, (Bridge.stage_times_eq pd n).2.2.2.1, (Bridge.stage_times_eq pd n).2.2.1]
        change (Protocol.Readout.stageSetup pd n).t1 pd.pr pd.th +
            (Protocol.Readout.inputs pd n).steerLen / (Protocol.Readout.inputs pd n).Gam = _
        rw [hinpSt, hinpGam]
        unfold SkeletonReadout.Lam
        rw [one_div]
      lamMax_eq := by
        change steerRange P (n + 1) (logGain P N1 k (n + 1)) (S.sigma (n + 1 - 2))
          (S.sigma (n + 1 - 1)) = _
        unfold steerRange SkeletonReadout.Lam steerRate sinTilt SkeletonReadout.sTilt
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      lam_le_lamMax := hl1
      tA_chain := hwin
      tOne_lt_tB := by
        rw [(Bridge.stage_times_eq pd n).2.2.2.1, (Bridge.stage_times_eq pd n).2.2.1]
        change (Protocol.Readout.stageSetup pd n).t1 pd.pr pd.th <
          (Protocol.Readout.stageSetup pd n).t1 pd.pr pd.th +
            (Protocol.Readout.inputs pd n).steerLen / (Protocol.Readout.inputs pd n).Gam
        rw [hinpSt, hinpGam]
        have : 0 < steerRate P (n + 1) (logGain P N1 k (n + 1)) := hLam
        have : 0 < (1 + 1 / steerRate P (n + 1) (logGain P N1 k (n + 1))) /
            S.Gam P N1 k (n + 1) := by positivity
        linarith
      regular := hreg
      Lam_inv_le := by
        have hL : SkeletonReadout.Lam P N1 k (n + 1) = logGain P N1 k (n + 1) := by
          unfold SkeletonReadout.Lam steerRate; rw [ite_eq_right (by omega)]
        rw [inv_le_iff_one_le_mul₀ hLam, hL]; linarith
      sinTilt_pos := hsin
      Gam_pos := hGam0
      Gam_eq := hGam
      Lam_pos := hLam
      N_ne := hN
    }

/-- The schedule facts from a solution of the stage field at `lam`, under valid windows, an
admissible design, small `εs`, the schedule and (H) at stage `n + 1`, for `t'` in the steer and
`lam` in `[0, lamMax]`. -/
theorem facts_sched_of_solves {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 :
      ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (h2m : 2 ≤ n + 1)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
    (ht1 : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤ t')
    (ht2 : t' ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))
    (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1))
    : SteerSchedFacts W P εs N1 k n lam t' :=
  facts_sched_of_regular hW hP hsmall hsched h2m (fun _ _ ↦ hsol) hH ht1 ht2 hl0 hl1

/-- The schedule facts when the stage takes no default branch, the solution coming from
`RunGlue.solvesOn_family`. -/
theorem facts_sched_of_closed {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 :
      ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (h2m : 2 ≤ n + 1)
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
    (ht1 : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤ t')
    (ht2 : t' ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))
    (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1))
    : SteerSchedFacts W P εs N1 k n lam t' :=
  facts_sched_of_regular hW hP hsmall hsched h2m
    (fun hreg hlam ↦ RunGlue.solvesOn_family hreg hND hlam) hH ht1 ht2 hl0 hl1

/-- Schedule facts upgrade to full steer facts once the readout chart bounds and the length
bound of the bootstrap hold and the first chi coefficient is positive. -/
private theorem SteerSchedFacts.toSteerFacts {W : StageWindows} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerSchedFacts W P εs N1 k n lam t')
    (hB : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (hBJ : BootBJ W (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (hχ : 0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    SteerFacts W P εs N1 k n lam t' := by
  have hchart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n) t',
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        0 < ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta j t) 1 := by
    intro t ht j hj1 hjn
    have ht' : t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t' := by
      rw [hF.tIn_eq]; exact ht
    have h := ((hB.2 t ht').2.1 j hj1 (by omega)).2.2
    exact lt_trans (by norm_num) h
  exact { hF with chiOne_pos := hχ, chart := hchart, len_le := hBJ.2.2 }

/-- The full steer facts from a solution of the stage field, the bootstrap boxes `BootB` and
`BootBJ` up to `t'`, and `chiOne > 0`. -/
theorem facts_of_solves {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (h2m : 2 ≤ n + 1)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
    (hB : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (hBJ : BootBJ W (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (ht1 : (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1) ≤ t')
    (ht2 : t' ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1))
    (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1))
    (hχ : 0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    SteerFacts W P εs N1 k n lam t' :=
  (facts_sched_of_solves hW hP hsmall hsched h2m hsol hH ht1 ht2 hl0 hl1).toSteerFacts hB hBJ hχ

/-- The full steer facts from the hypotheses of Lemma 4.14 at kick `lam` up to `t'`, when the runs
of the stage take no default. -/
theorem facts_of_hypRuns {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (hND : NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      lam t') :
    SteerFacts W P εs N1 k n lam t' := by
  obtain ⟨-, h2m, hH, hB, hBJ, ht1, ht2, -, hl0, hl1, -, hχ1, -⟩ := hhyp
  have hχ : 0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) := by
    obtain ⟨hlo, -⟩ := hχ1
    simp only [Window.relTol] at hlo
    linarith [hsmall.halfChi1]
  exact (facts_sched_of_regular hW hP hsmall hsched h2m
    (fun hreg hlam ↦ ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt hreg lam _ _)
      (hND.2.2.2 lam hlam)) hH ht1 ht2 hl0 hl1).toSteerFacts hB hBJ hχ

/-- The full steer facts from the hypotheses of Lemma 4.14 at kick `lam` up to `t'`, when the stage
takes no default branch. -/
theorem facts_of_hyp {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} {lam t' : ℝ}
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      lam t') :
    SteerFacts W P εs N1 k n lam t' :=
  facts_of_hypRuns hW hP hsmall hsched ⟨hND.1, hND.2.1, hND.2.2.1, hND.2.2.2.1⟩ hhyp

/-- If `N1 > 1`, every frequency `N_j` with `j ≥ 1` exceeds `1`. -/
theorem one_lt_N_of_one {P : DesignParams} {N1 : ℝ} (h : 1 < N1) :
    ∀ j : ℕ, 1 ≤ j → 1 < N P N1 j := by
  intro j hj
  induction j with
  | zero => exact absurd hj (by omega)
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact h
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      change 1 < N P N1 (i' + 1) ^ Q P (i' + 2)
      have hQ : Q P (i' + 2) ≠ 0 := by unfold Q; omega
      exact one_lt_pow₀ (ih (by omega)) hQ

/-- On the steer, the top amplitude of the family readout satisfies `Theta' = a Omega`. -/
theorem SteerFactsCore.hasDerivAt_Theta_top {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFactsCore W P N1 k n lam t') {t : ℝ}
    (ht : t ∈ Ioo (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t') :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) τ)
      ((Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t *
        (Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1) t) t := by
  have ht' : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :=
    ⟨hF.tIn_le_tOne.trans_lt ht.1, ht.2.trans_le hF.le_tB⟩
  have h := ReadoutAlong.familyReadout_hasDerivAt_Theta W P N1 k lam hF.sol (Fin.last n) ht'
    (fun i' hi' ↦ hF.chart t ⟨ht'.1.le, ht.2.le⟩ (i'.val + 1) (by omega)
      (by simp [Fin.val_last] at hi'; omega))
  simpa [Fin.val_last] using h

/-- On the steer `[tOne, t']`, the top amplitude of the family readout is continuous. -/
theorem SteerFactsCore.continuousOn_Theta_top {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFactsCore W P N1 k n lam t') :
    ContinuousOn ((Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1))
      (Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t') := by
  have h := (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k lam hF.sol (Fin.last n)).2
  simp only [Fin.val_last] at h
  exact h.mono (Icc_subset_Icc hF.tIn_le_tOne hF.le_tB)

/-- `Theta' = a Omega` for the top layer on the steer, from the full steer facts. -/
theorem SteerFacts.hasDerivAt_Theta_top {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFacts W P εs N1 k n lam t') {t : ℝ}
    (ht : t ∈ Ioo (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t') :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) τ)
      ((Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t *
        (Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1) t) t :=
  hF.toSteerFactsCore.hasDerivAt_Theta_top ht

/-- The top amplitude is continuous on the steer, from the full steer facts. -/
theorem SteerFacts.continuousOn_Theta_top {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFacts W P εs N1 k n lam t') :
    ContinuousOn ((Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1))
      (Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t') :=
  hF.toSteerFactsCore.continuousOn_Theta_top

/-- The normalized kick `lam / (Lam sin s)` lies in `[0, cLam]`. -/
theorem SteerFacts.muSteer_mem {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} {lam t' : ℝ} (hF : SteerFacts W P εs N1 k n lam t') :
    0 ≤ muSteer P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam ∧
      muSteer P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam ≤ P.cLam := by
  have hpos := mul_pos hF.Lam_pos hF.sinTilt_pos
  unfold muSteer
  refine ⟨div_nonneg hF.lam_mem.1 hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  have h := hF.lam_le_lamMax
  rw [hF.lamMax_eq] at h
  linarith

/-- Model time `0` is the start `tOne` of the steer. -/
private theorem steerTime_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) :
    steerTime P N1 k S m 0 = S.tOne m := by
  simp [steerTime]

/-- The end of the model interval is the time `t'`. -/
private theorem steerTime_tauEnd {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (lam t' : ℝ) (hΓ : S.Gam P N1 k m ≠ 0) :
    steerTime P N1 k S m (steerSystemOf P N1 k S m lam t').tauEnd = t' := by
  change S.tOne m + S.Gam P N1 k m * (t' - S.tOne m) / S.Gam P N1 k m = t'
  field_simp
  ring

/-- At the end of the model interval, `W = Omega_{m-1}(t') / σ_{m-1}`. -/
theorem steerSystemOf_W_tauEnd {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (lam t' : ℝ) (hΓ : S.Gam P N1 k m ≠ 0) :
    (steerSystemOf P N1 k S m lam t').W (steerSystemOf P N1 k S m lam t').tauEnd =
      S.Omega (m - 1) t' / S.sigma (m - 1) := by
  change Wsh S m (steerTime P N1 k S m _) = _
  rw [steerTime_tauEnd lam t' hΓ]
  rfl

/-- At the end of the model interval, `logP = log Pamp_m(t')`. -/
theorem steerSystemOf_logP_tauEnd {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (lam t' : ℝ) (hΓ : S.Gam P N1 k m ≠ 0) :
    (steerSystemOf P N1 k S m lam t').logP (steerSystemOf P N1 k S m lam t').tauEnd =
      Real.log (S.Pamp m t') := by
  change Real.log (S.Pamp m (steerTime P N1 k S m _)) = _
  rw [steerTime_tauEnd lam t' hΓ]

/-- At model time `0`, `logP = log Pamp_m(tOne)`. -/
theorem steerSystemOf_logP_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) :
    (steerSystemOf P N1 k S m lam t').logP 0 = Real.log (S.Pamp m (S.tOne m)) := by
  change Real.log (S.Pamp m (steerTime P N1 k S m 0)) = _
  rw [steerTime_zero]

/-- The model time `Γ (t - tOne)` corresponds to the time `t`. -/
theorem steerTime_of (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    {t : ℝ} (hΓ : S.Gam P N1 k m ≠ 0) :
    steerTime P N1 k S m (S.Gam P N1 k m * (t - S.tOne m)) = t := by
  unfold steerTime
  field_simp
  ring

/-- For `t ∈ [tOne, t']` the model time `Γ (t - tOne)` lies in the model interval. -/
theorem tau_mem_of {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {lam t' t : ℝ} (hΓ : 0 < S.Gam P N1 k m) (ht : t ∈ Icc (S.tOne m) t') :
    S.Gam P N1 k m * (t - S.tOne m) ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd := by
  refine ⟨mul_nonneg hΓ.le (by linarith [ht.1]), ?_⟩
  change S.Gam P N1 k m * (t - S.tOne m) ≤ S.Gam P N1 k m * (t' - S.tOne m)
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΓ.le

/-- At model time `Γ (t - tOne)`, `W = Omega_{m-1}(t) / σ_{m-1}`. -/
theorem steerSystemOf_W_of (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (lam t' : ℝ) {t : ℝ} (hΓ : S.Gam P N1 k m ≠ 0) :
    (steerSystemOf P N1 k S m lam t').W (S.Gam P N1 k m * (t - S.tOne m)) =
      S.Omega (m - 1) t / S.sigma (m - 1) := by
  change Wsh S m (steerTime P N1 k S m _) = _
  rw [steerTime_of P N1 k S m hΓ]
  rfl

/-- The landed vorticity of the previous layer. If the model window on `W` at the root holds for
every model with hypotheses at size `δ ≤ δ₀`, the read-off model satisfies them, the steer has its
full length and the top slope vanishes at `t'`, then `Omega_{m-1}(t')` lies in
`[(1/3 - K δ) σ, (1 + vbar + K δ) σ]`. -/
theorem landing_W_window {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {lam t' δ K δ₀ : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hitem : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ M : SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ →
      M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
      1 / 3 - K * δ ≤ M.W M.steerEnd ∧ M.W M.steerEnd ≤ 1 + W.vbar + K * δ)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hMH : (steerSystemOf P N1 k S m lam t').ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ)
    (hend : S.Gam P N1 k m * (t' - S.tOne m) = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹)
    (hroot : S.slope m t' = 0) (hσ : 0 < S.sigma (m - 1)) :
    (1 / 3 - K * δ) * S.sigma (m - 1) ≤ S.Omega (m - 1) t' ∧
      S.Omega (m - 1) t' ≤ (1 + W.vbar + K * δ) * S.sigma (m - 1) := by
  set M := steerSystemOf P N1 k S m lam t'
  have hte : M.tauEnd = M.steerEnd := hend
  have hv : M.v M.steerEnd = 0 := by
    rw [← hte]
    change vsh P N1 S m (steerTime P N1 k S m M.tauEnd) = 0
    rw [steerTime_tauEnd lam t' hΓ.ne']
    simp [vsh, hroot]
  have h := hitem δ hδ hδ₀ M hMH hte hv
  rw [← hte, steerSystemOf_W_tauEnd lam t' hΓ.ne'] at h
  exact ⟨(le_div_iff₀ hσ).1 h.1, (div_le_iff₀ hσ).1 h.2⟩

/-- The log length of the top covector on the steer: from the model window on `rho`,
`-K δ ≤ rho_m(t) ≤ log(3/2) + K δ` for `t ∈ [tOne, t']`. -/
private theorem rho_steer_window {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' δ K δ₀ : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hitem : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ M : SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ →
      ∀ τ ∈ Icc 0 M.tauEnd, -(K * δ) ≤ Real.log (M.chi τ) ∧
        Real.log (M.chi τ) ≤ Real.log (3 / 2) + K * δ)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hMH : (steerSystemOf P N1 k S m lam t').ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ)
    {t : ℝ} (ht : t ∈ Icc (S.tOne m) t') :
    -(K * δ) ≤ S.rho m t ∧ S.rho m t ≤ Real.log (3 / 2) + K * δ := by
  have h := hitem δ hδ hδ₀ _ hMH (S.Gam P N1 k m * (t - S.tOne m)) (tau_mem_of hΓ ht)
  have heq : (steerSystemOf P N1 k S m lam t').chi (S.Gam P N1 k m * (t - S.tOne m)) =
      ‖S.zeta m t‖ := by
    change chi S m (steerTime P N1 k S m _) = _
    rw [steerTime_of P N1 k S m hΓ.ne']
    rfl
  rw [heq] at h
  exact h

/-- The gain of the top amplitude over the steer: from the model window, once the steer has lasted
at least one unit of model time, `log Pamp(t') - log Pamp(tOne)` lies in
`[I0 - K δ, vbar + K δ]`. -/
theorem landing_gain_window {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {lam t' δ K δ₀ : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hitem : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ M : SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ →
      (∀ τ ∈ Icc 0 M.tauEnd, -(K * δ) ≤ M.logP τ - M.logP 0 ∧ M.logP τ - M.logP 0 ≤ W.vbar + K *
      δ) ∧
        ∀ τ ∈ Icc 1 M.tauEnd, I0 - K * δ ≤ M.logP τ - M.logP 0)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hMH : (steerSystemOf P N1 k S m lam t').ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ)
    (ht1 : S.tOne m ≤ t') (hone : 1 ≤ S.Gam P N1 k m * (t' - S.tOne m)) :
    I0 - K * δ ≤ Real.log (S.Pamp m t') - Real.log (S.Pamp m (S.tOne m)) ∧
      Real.log (S.Pamp m t') - Real.log (S.Pamp m (S.tOne m)) ≤ W.vbar + K * δ := by
  obtain ⟨hall, hdip⟩ := hitem δ hδ hδ₀ _ hMH
  have hτ : (steerSystemOf P N1 k S m lam t').tauEnd ∈
      Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd :=
    ⟨mul_nonneg hΓ.le (by linarith), le_rfl⟩
  have h1 := (hall _ hτ).2
  have h2 := hdip (steerSystemOf P N1 k S m lam t').tauEnd ⟨hone, le_rfl⟩
  rw [steerSystemOf_logP_tauEnd lam t' hΓ.ne', steerSystemOf_logP_zero] at h1 h2
  exact ⟨h2, h1⟩

/-- The length ratio of the top covector after the first unit of model time: from the model window,
`‖ζ(t)‖ / ‖ζ(tOne)‖` lies in `[1 - K δ, 3/2 + K δ]`. -/
theorem chi_dip_window {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {lam t' δ K δ₀ : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hitem : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ M : SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ →
      ∀ τ ∈ Icc 1 M.tauEnd, 1 - K * δ ≤ M.chi τ / M.chi1 ∧ M.chi τ / M.chi1 ≤ 3 / 2 + K * δ)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hMH : (steerSystemOf P N1 k S m lam t').ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ)
    {t : ℝ} (ht : t ∈ Icc (S.tOne m) t') (hone : 1 ≤ S.Gam P N1 k m * (t - S.tOne m)) :
    1 - K * δ ≤ ‖S.zeta m t‖ / ‖S.zeta m (S.tOne m)‖ ∧
      ‖S.zeta m t‖ / ‖S.zeta m (S.tOne m)‖ ≤ 3 / 2 + K * δ := by
  have h := hitem δ hδ hδ₀ _ hMH (S.Gam P N1 k m * (t - S.tOne m)) ⟨hone, (tau_mem_of hΓ ht).2⟩
  have heq : (steerSystemOf P N1 k S m lam t').chi (S.Gam P N1 k m * (t - S.tOne m)) =
      ‖S.zeta m t‖ := by
    change chi S m (steerTime P N1 k S m _) = _
    rw [steerTime_of P N1 k S m hΓ.ne']
    rfl
  rw [heq] at h
  exact h

/-- The landing windows at `tB` from the model links. If the read-off model at size
`(1 + kRed + kChi1 + kW0 + kV0) εs` satisfies the model hypotheses, the steer has its full length
and the top slope vanishes at `tB`, then the previous vorticity lies in
`[(1/3 - c εs) σ, (1 + vbar + c εs) σ]` with `c = kOmegaLand - kBlendPrev`, `rho_m(tB)` lies in
`[-kRhoLand εs, log(3/2) + kRhoLand εs]`, and the gain of the top amplitude over the steer lies in
`[I0 - (kGain - kBlendGain) εs, vbar + (kGain - kBlendGain) εs]`. -/
theorem steer_landing_windows_at_lam {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {lam : ℝ}
    (ml : ModelLinks W L P εs) (hL : L.Valid) (hεs : 0 < εs) (hΓ : 0 < S.Gam P N1 k m)
    (hσ : 0 < S.sigma (m - 1))
    (hMH : (steerSystemOf P N1 k S m lam (S.tB m)).ModelHyp ⟨P.eta, P.eta2⟩ P.cLam
      ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs))
    (htB : S.tB m = S.tOne m + (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) / S.Gam P N1 k m)
    (hLam : 0 < SkeletonReadout.Lam P N1 k m) (hroot : S.slope m (S.tB m) = 0) :
    ((1 / 3 - (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (m - 1) ≤
        S.Omega (m - 1) (S.tB m) ∧
      S.Omega (m - 1) (S.tB m) ≤
        (1 + W.vbar + (L.kOmegaLand - L.kBlendPrev) * εs) * S.sigma (m - 1)) ∧
    (-(L.kRhoLand * εs) ≤ S.rho m (S.tB m) ∧
      S.rho m (S.tB m) ≤ Real.log (3 / 2) + L.kRhoLand * εs) ∧
    (I0 - (L.kGain - L.kBlendGain) * εs ≤
        Real.log (S.Pamp m (S.tB m)) - Real.log (S.Pamp m (S.tOne m)) ∧
      Real.log (S.Pamp m (S.tB m)) - Real.log (S.Pamp m (S.tOne m)) ≤
        W.vbar + (L.kGain - L.kBlendGain) * εs) := by
  set δ := (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs with hδdef
  have hD : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hδ : 0 < δ := mul_pos hD hεs
  have hend : S.Gam P N1 k m * (S.tB m - S.tOne m) = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹ := by cas
  have ht1 : S.tOne m ≤ S.tB m := by
    rw [htB]
    have : 0 < (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) / S.Gam P N1 k m := by positivity
    linarith
  have hone : 1 ≤ S.Gam P N1 k m * (S.tB m - S.tOne m) := by
    rw [hend]; have : 0 < (SkeletonReadout.Lam P N1 k m)⁻¹ := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, δ₀, _, -, hitem, hdom, -, -, hδ₀⟩ := ml.landingW
    have h := landing_W_window (W := W) hΓ hitem hδ hδ₀ hMH hend hroot hσ
    have hKε : K * δ ≤ (L.kOmegaLand - L.kBlendPrev) * εs := by
      rw [hδdef]; nlinarith
    constructor
    · refine le_trans ?_ h.1
      exact mul_le_mul_of_nonneg_right (by linarith) hσ.le
    · refine h.2.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hσ.le
  · obtain ⟨K, δ₀, _, -, hitem, hdom, hδ₀⟩ := ml.rhoSteer
    have h := rho_steer_window (lam := lam) hΓ hitem hδ hδ₀ hMH ⟨ht1, le_rfl⟩
    have hKε : K * δ ≤ L.kRhoLand * εs := by rw [hδdef]; nlinarith
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · obtain ⟨K, δ₀, _, -, hitem, hdom, -, -, hδ₀⟩ := ml.landingGain
    have h := landing_gain_window (W := W) (lam := lam) hΓ hitem hδ hδ₀ hMH ht1 hone
    have hKε : K * δ ≤ (L.kGain - L.kBlendGain) * εs := by rw [hδdef]; nlinarith
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The layer of `layerWith` at index `0` is the trivial layer with identity flow map and zero
amplitudes. -/
private theorem layerWith_at_zero (pd : Protocol.ProtocolData) (m : ℕ) (l t : ℝ) :
    Protocol.layerWith pd m l 0 t =
      Layer.mk (ContinuousLinearMap.id ℝ BoussinesqBlowup.R2) 0 0 := by
  unfold Protocol.layerWith
  rw [dite_eq_right (fun h ↦ absurd h.2.1 (lt_irrefl 0)), ite_eq_right (lt_irrefl 0)]

/-- The unit vector of a continuous nonvanishing curve is continuous. -/
private theorem continuousOn_unitVec_comp {f : ℝ → BoussinesqBlowup.R2} {I : Set ℝ}
    (hf : ContinuousOn f I)
    (h0 : ∀ t ∈ I, f t ≠ 0) : ContinuousOn (fun t ↦ Mat2.unitVec (f t)) I := by
  unfold Mat2.unitVec
  exact (continuousOn_const.div hf.norm fun t ht ↦ norm_ne_zero_iff.2 (h0 t ht)).smul hf

/-- The read-off model solves its reduced equations, given the core steer facts, `n ≥ 1`, the old
ramps at `1` on the steer, the steer prescription for the top covector and `Theta < 0` for the top
layer. -/
theorem SteerFactsCore.reducedEqs_of_parts {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFactsCore W P N1 k n lam t')
    (hP : P.Admissible) (hn : 1 ≤ n)
    (hrampI : ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      ∀ i ∈ Finset.Ico 1 (n + 1), (Protocol.familyReadout W P N1 k (n + 1) lam).ramp P N1 k i t = 1)
    (hsteer : ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t) 0 =
        (Protocol.familyReadout W P N1 k (n + 1) lam).ZsteerAt P N1 k (n + 1) lam t)
    (hκ1 : kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) ≠ 0)
    (hκI : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t ≠ 0)
    (hneg : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0) :
    (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t').ReducedEqs
      ⟨P.eta, P.eta2⟩ := by
  have h2m : 2 ≤ n + 1 := by omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set S := Protocol.familyReadout W P N1 k (n' + 1 + 1) lam
  set pd := Protocol.protocolData W.CS P N1 k
  set I := Icc (Protocol.Readout.tOne pd (n' + 1)) t'
  have hIw : I ⊆ Icc (Protocol.Readout.tIn pd (n' + 1)) (Protocol.Readout.tB pd (n' + 1)) :=
    Icc_subset_Icc hF.tIn_le_tOne hF.le_tB
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo (S.tOne (n' + 1 + 1)) t' →
      t ∈ Ioo (Protocol.Readout.tIn pd (n' + 1)) (Protocol.Readout.tB pd (n' + 1)) := by
    intro t ht
    rw [hF.tOne_eq] at ht
    exact ⟨hF.tIn_le_tOne.trans_lt ht.1, ht.2.trans_le hF.le_tB⟩
  have hIcc : Icc (S.tOne (n' + 1 + 1)) t' = I := by rw [hF.tOne_eq]
  have hth : 0 ≤ pd.th.detLo ∧ 0 ≤ pd.th.lenLo ∧ 0 ≤ pd.th.z2Lo := by
    have h := ReadoutAlong.thresholds_protocolData W.CS P N1 k
    exact ⟨h.det, h.len, h.z2⟩
  have hnd : ∀ t ∈ I, ∀ j : Fin (n' + 1 + 1),
      Mat2.det (S.M (j.val + 1) t) ≠ 0 ∧ S.zeta (j.val + 1) t ≠ 0 ∧
        (n' + 1 + 1 ≤ j.val + 2 → 0 < S.zeta (j.val + 1) t 1) :=
    fun t ht j ↦ SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth j
      (hIw ht) (hIw ht)
  have hκ : ∀ t ∈ I, kappa S (n' + 1 + 1) t ≠ 0 := hκI
  have hψ : ContinuousOn S.psi I :=
    (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hF.sol 0).2.2.mono hIw
  have hz0 : ∀ t, Protocol.layerWith pd (n' + 1 + 1) lam 0 t =
      Layer.mk (ContinuousLinearMap.id ℝ BoussinesqBlowup.R2) 0 0 := fun t ↦ layerWith_at_zero pd _
        lam t
  have hζc : ∀ j ≤ n' + 1 + 1, ContinuousOn (S.zeta j) I := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have : S.zeta 0 = fun _ ↦ Mat2.cotrans (ContinuousLinearMap.id ℝ BoussinesqBlowup.R2)
          (Protocol.pCovNo pd 0) := by
        funext t
        change Mat2.cotrans (Protocol.layerWith pd (n' + 1 + 1) lam 0 t).M _ = _
        rw [hz0 t]; rfl
      rw [this]; exact continuousOn_const
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hF.sol ⟨i, by omega⟩).1.mono
        hIw
  have hΘΩ : ∀ j ≤ n' + 1 + 1, ContinuousOn (S.Theta j) I ∧ ContinuousOn (S.Omega j) I := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have h1 : S.Theta 0 = fun _ ↦ 0 := by
        funext t; change (Protocol.layerWith pd (n' + 1 + 1) lam 0 t).Theta = 0; rw [hz0 t]; rfl
      have h2 : S.Omega 0 = fun _ ↦ 0 := by
        funext t; change (Protocol.layerWith pd (n' + 1 + 1) lam 0 t).Omega = 0; rw [hz0 t]; rfl
      rw [h1, h2]; exact ⟨continuousOn_const, continuousOn_const⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h := ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k lam hF.sol ⟨i, by omega⟩
      exact ⟨h.2.mono hIw, h.1.mono hIw⟩
  have hφ : ∀ j ≤ n' + 1 + 1, ContinuousOn (S.phi j) I := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have : S.phi 0 = fun _ ↦ Real.arcsin ((Mat2.unitVec (Mat2.cotrans
          (ContinuousLinearMap.id ℝ BoussinesqBlowup.R2) (Protocol.pCovNo pd 0))) 0) := by
        funext t
        change Real.arcsin
            ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith pd (n' + 1 + 1) lam 0 t).M
          _)) 0) = _
        rw [hz0 t]; rfl
      rw [this]; exact continuousOn_const
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h0 : ∀ t ∈ I, S.zeta (i + 1) t ≠ 0 := fun t ht ↦ (hnd t ht ⟨i, by omega⟩).2.1
      change ContinuousOn (fun t ↦ Real.arcsin ((Mat2.unitVec (S.zeta (i + 1) t)) 0)) I
      have hu := continuousOn_unitVec_comp (hζc (i + 1) hj) h0
      have hc : ContinuousOn (fun t ↦ (Mat2.unitVec (S.zeta (i + 1) t)) 0) I :=
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hu).congr (fun _ _ ↦ rfl)
      exact Real.continuous_arcsin.comp_continuousOn hc
  have hη : ∀ s : ℝ, 1 ≤ s → P.eta s = 1 := hP.eta_one
  have hη₂ : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ absurd (hP.eta2_support h).1 (not_lt.2 hy)
  have hζ0 : ∀ t ∈ I, S.zeta (n' + 1 + 1) t ≠ 0 := fun t ht ↦ (hnd t ht (Fin.last (n' + 1))).2.1
  obtain ⟨cchi, cW, cc1, cd1, cc2, cc3, cd2, cd3, ca⟩ :=
    SteerSystemBridge.continuousOn_coefficients (lam := lam) hψ hφ hζc (fun j hj ↦ (hΘΩ j hj).1)
      (fun j hj ↦ (hΘΩ j hj).2) hP.eta_smooth.continuous hP.eta2_smooth.continuous
      (hF.N_ne _ (by omega)) hF.sinTilt_pos.ne' hζ0 hκ
  have cd4 := SteerSystemBridge.continuousOn_coefD4 ca cc2 cchi
    (fun t ht ↦ by exact norm_ne_zero_iff.2 (hζ0 t ht))
  have hΘc := (hΘΩ (n' + 1 + 1) le_rfl).1
  have hΩc := (hΘΩ (n' + 1 + 1) le_rfl).2
  have hΘne : ∀ t ∈ I, S.Theta (n' + 1 + 1) t ≠ 0 := fun t ht ↦ (hneg t ht).ne
  have cv := SteerSystemBridge.continuousOn_vsh (P := P) (N1 := N1) hΘc hΩc hΘne
  rw [← hIcc] at cchi cW cv hΘc cc1 cd1 cc2 cc3 cd2 cd3 cd4
  refine SteerSystemBridge.reducedEqs_steerSystemOf h2m hF.Gam_pos (hF.N_ne _ (by omega))
    hF.chiOne_pos.ne' hF.Lam_pos hη hη₂ hκ1
    cchi cW cv hΘc (fun t ht ↦ hneg t (hIcc ▸ ht)) cc1 cd1 cc2 cc3 cd2 cd3 cd4
    (fun s ↦ ReadoutAlong.familyReadout_zeta_coherent W P N1 k _ lam _ s)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_)
  · have h := ReadoutAlong.familyReadout_hasDerivAt_M W P N1 k lam hF.sol (Fin.last (n' + 1))
      (hIoo ht) (fun i' hi' ↦ hF.chart t ⟨(hIoo ht).1.le, ht.2.le⟩ (i'.val + 1) (by omega)
        (by simp [Fin.val_last] at hi'; omega))
    simpa [Fin.val_last] using h
  · exact (hnd t (hIcc ▸ Ioo_subset_Icc_self ht) (Fin.last (n' + 1))).1
  · exact hF.hasDerivAt_Theta_top (hF.tOne_eq ▸ ht)
  · have h := ReadoutAlong.familyReadout_hasDerivAt_Omega W P N1 k lam hF.sol (Fin.last (n' + 1))
      (hIoo ht)
    simpa [Fin.val_last] using h
  · have h := ReadoutAlong.familyReadout_hasDerivAt_Omega W P N1 k lam hF.sol ⟨n', by omega⟩
      (hIoo ht)
    simpa using h
  · have h := (hnd t (hIcc ▸ Ioo_subset_Icc_self ht) ⟨n', by omega⟩).2.2 (by simp)
    exact ReadoutAlong.familyReadout_zeta_chart W P N1 k _ lam _ t (by simpa using h)
  · have h := (hnd t (hIcc ▸ Ioo_subset_Icc_self ht) (Fin.last (n' + 1))).2.2
      (by simp [Fin.val_last])
    exact ReadoutAlong.familyReadout_zeta_chart W P N1 k _ lam _ t (by simpa [Fin.val_last] using h)
  · exact hsteer t (Ioo_subset_Icc_self ht)
  · exact hrampI t ht
  · exact hζ0 t (hIcc ▸ Ioo_subset_Icc_self ht)
  · exact hκ t (hIcc ▸ Ioo_subset_Icc_self ht)

/-- The read-off model solves its reduced equations, from the full steer facts, the hypotheses of
Lemma 4.14 and `Theta < 0` for the top layer on the steer. -/
theorem SteerFacts.reducedEqs {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hF : SteerFacts W P εs N1 k n lam t')
    (hP : P.Admissible)
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      lam t')
    (hneg : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0) :
    (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t').ReducedEqs
      ⟨P.eta, P.eta2⟩ := by
  obtain ⟨hsm, h2m, hH, -, -, -, -, -, -, -, hsteer, -, -, -, hκ1, -, -, -, -, hκA⟩ := hhyp
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  refine hF.toSteerFactsCore.reducedEqs_of_parts hP (by omega) (fun t ht ↦ ?_) hsteer hκ1.ne'
    (fun t ht ↦ ?_) hneg
  · have htin : S.tIn (n + 1) ≤ t := by
      rw [hF.tIn_eq]; rw [hF.tOne_eq] at ht; exact hF.tIn_le_tOne.trans ht.1.le
    exact SteerSystemBridge.ramp_eq_one_of_hypH hH.1 hP.eta_one htin
  · have htI : t ∈ Icc (S.tIn (n + 1)) t' := by
      rw [hF.tIn_eq]; exact ⟨hF.tIn_le_tOne.trans ht.1, ht.2⟩
    have h := (hκA t htI).1
    have h2 : 0 < (1 - L.kKappa * εs) * sinTilt P N1 k S (n + 1) :=
      mul_pos (by linarith [hsm.halfKappa]) hF.sinTilt_pos
    exact (h2.trans_le h).ne'

end SteerClosedFacts
end StageAux
end Skeleton
end AffineCore
