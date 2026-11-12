/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.RowV567

/-!
# The leaf statements of Proposition 4.11

Theorem A proves its ladder bounds by the master induction of Proposition 4.11: eleven rows `E1` to
`E7psi` (`RowName`), each raised from order `n` to `n + 1` with a new constant `Phi r n C`. The step
leaves (`AngleGapStepStatement` to `StirringAngleStepStatement`) state, for every skeleton run with
its facts, that when all rows hold at order `n` (and the rows a step depends on already hold at
`n + 1`) the row holds at `n + 1` for the stepped constants. The finer leaves (such as
`AngleGapSmallnessStatement` or `VorticityRowStatement`) are the pieces of those steps: smallness of
the size bounds, membership of the composed quantities, and the high and low stage inequalities.
Their proofs are in `AffineCore/Proofs/Main`.
-/

public section

namespace AffineCore

/-- Step leaf of Proposition 4.11 for row `E1`: for every run, when all rows hold for `C` at order
`n`, row `E1` holds at order `n + 1` for `stepSeq C n (Phi E1 n C)`. -/
@[expose] def AngleGapStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E1 (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E1 (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) :=
  L.v1

/-- Step leaf of Proposition 4.11 for row `E2rho`: for every run, when all rows hold for `C` at
order `n`, row `E2rho` holds at order `n + 1` for `stepSeq C n (Phi E2rho n C)`. -/
@[expose] def CovectorLogStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2rho (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2rho (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) :=
  L.v2rho

/-- Step leaf of Proposition 4.11 for row `E2zeta`: for every run, when all rows hold for `C` at
order `n` and row `E2rho` at order `n + 1`, row `E2zeta` holds at order `n + 1` for
`stepSeq C n (Phi E2zeta n C)`. -/
@[expose] def CovectorLengthStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2rho (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2rho (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) :=
  L.v2zeta

/-- Step leaf of Proposition 4.11 for row `E4`: for every run, when all rows hold for `C` at order
`n`, row `E4` holds at order `n + 1` for `stepSeq C n (Phi E4 n C)`. -/
@[expose] def VorticityStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E4 (stepSeq C n (MasterPhi.Phi run.phiEnv .E4 n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E4 (stepSeq C n (MasterPhi.Phi run.phiEnv .E4 n C)) (n + 1) :=
  L.v3

/-- Step leaf of Proposition 4.11 for row `E3`: for every run, when all rows hold for `C` at order
`n`, row `E3` holds at order `n + 1` for `stepSeq C n (Phi E3 n C)`. -/
@[expose] def AmplitudeStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E3 (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E3 (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) :=
  L.v4

/-- Step leaf of Proposition 4.11 for row `E5`: for every run, when all rows hold for `C` at order
`n` and row `E2zeta` at order `n + 1`, row `E5` holds at order `n + 1` for
`stepSeq C n (Phi E5 n C)`. -/
@[expose] def TiltStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) →
      (run.rowSystem H).Row .E5 (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) →
      (run.rowSystem H).Row .E5 (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) :=
  L.v5

/-- Step leaf of Proposition 4.11 for row `E6`: for every run, when all rows hold for `C` at order
`n`, row `E6` holds at order `n + 1` for `stepSeq C n (Phi E6 n C)`. -/
@[expose] def TopPairStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E6 (stepSeq C n (MasterPhi.Phi run.phiEnv .E6 n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E6 (stepSeq C n (MasterPhi.Phi run.phiEnv .E6 n C)) (n + 1) :=
  L.v6

/-- Step leaf of Proposition 4.11 for row `E7theta`: for every run, when all rows hold for `C` at
order `n` and row `E1` at order `n + 1`, row `E7theta` holds at order `n + 1` for
`stepSeq C n (Phi E7theta n C)`. -/
@[expose] def PairAngleStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E1 (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) →
      (run.rowSystem H).Row .E7theta (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E1 (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) →
      (run.rowSystem H).Row .E7theta
        (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) :=
  L.v7theta

/-- Step leaf of Proposition 4.11 for row `E7A`: for every run, when all rows hold for `C` at order
`n` and rows `E2zeta`, `E3` at order `n + 1`, row `E7A` holds at order `n + 1` for
`stepSeq C n (Phi E7A n C)`. -/
@[expose] def GradientAmplitudeStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) →
      (run.rowSystem H).Row .E3 (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) →
      (run.rowSystem H).Row .E7A (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E2zeta (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) →
      (run.rowSystem H).Row .E3 (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) →
      (run.rowSystem H).Row .E7A (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) :=
  L.v7A

/-- Step leaf of Proposition 4.11 for row `E7G`: for every run, when all rows hold for `C` at order
`n` and rows `E7theta`, `E7A` at order `n + 1`, row `E7G` holds at order `n + 1` for
`stepSeq C n (Phi E7G n C)`. -/
@[expose] def EffectiveGradientStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E7theta (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) →
      (run.rowSystem H).Row .E7A (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) →
      (run.rowSystem H).Row .E7G (stepSeq C n (MasterPhi.Phi run.phiEnv .E7G n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E7theta (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) →
      (run.rowSystem H).Row .E7A (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) →
      (run.rowSystem H).Row .E7G (stepSeq C n (MasterPhi.Phi run.phiEnv .E7G n C)) (n + 1) :=
  L.v7G

/-- Step leaf of Proposition 4.11 for row `E7psi`: for every run, when all rows hold for `C` at
order `n` and rows `E7theta`, `E5` at order `n + 1`, row `E7psi` holds at order `n + 1` for
`stepSeq C n (Phi E7psi n C)`. -/
@[expose] def StirringAngleStepStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E7theta (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) →
      (run.rowSystem H).Row .E5 (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) →
      (run.rowSystem H).Row .E7psi (stepSeq C n (MasterPhi.Phi run.phiEnv .E7psi n C)) (n + 1)

example (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (L : StepLeaves (run.rowSystem H) (MasterPhi.Phi run.phiEnv) C n) :
    RowsHold (run.rowSystem H) C n →
      (run.rowSystem H).Row .E7theta (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) →
      (run.rowSystem H).Row .E5 (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) →
      (run.rowSystem H).Row .E7psi (stepSeq C n (MasterPhi.Phi run.phiEnv .E7psi n C)) (n + 1) :=
  L.v7psi

/-- Piece of Proposition 4.11 for every run with its facts: the smallness `V1SmallStmt` of the
size bounds that the composition rule of row `E1` needs, for stages `2 ≤ q ≤ l`. -/
@[expose] def AngleGapSmallnessStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ),
    1 ≤ l → 2 ≤ q → q ≤ l → run.V1SmallStmt l q

/-- Piece of Proposition 4.11 for every run with its facts: the high-stage inequality `V1_7_stmt` of
the `E1` step with the ratio `rho`, for stages `2 ≤ q ≤ l`. -/
@[expose] def AngleGapHighStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 1 ≤ l → 2 ≤ q → q ≤ l →
    run.V1_7_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the low-stage inequality `V1_8_stmt` of
the `E1` step with the ratio `rho`, for stages `2 ≤ q ≤ l`. -/
@[expose] def AngleGapLowStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 1 ≤ l → 2 ≤ q → q ≤ l →
    run.V1_8_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the smallness `V2SmallStmt` of the
size bounds for the composition rule of row `E2rho`. -/
@[expose] def CovectorLogSmallnessStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ),
    1 ≤ l → 2 ≤ q → q ≤ l → run.V2SmallStmt l q

/-- Piece of Proposition 4.11 for every run with its facts: under the rows at order `n`, `Vrho q` is
a member with the convolution constants (`V2_3_stmt`). -/
@[expose] def CovectorLogRhsMemberStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ),
    run.V2_3_stmt H C n l q

/-- Piece of Proposition 4.11 for every run with its facts: the high-stage inequality `V2_7_stmt` of
the `E2rho` step with the ratio `rho`. -/
@[expose] def CovectorLogHighStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 1 ≤ l → 2 ≤ q → q ≤ l →
    run.V2_7_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the low-stage inequality `V2_8_stmt` of
the `E2rho` step with the ratio `rho`. -/
@[expose] def CovectorLogLowStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 1 ≤ l → 2 ≤ q → q ≤ l →
    run.V2_8_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E2rho` from the `Vrho`
members and the two inequalities (`V2_9_stmt`). -/
@[expose] def CovectorLogRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ),
    run.V2_9_stmt H C n l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the smallness `V3SmallStmt` of the
tilt sizes for the composition rule. -/
@[expose] def VorticitySmallnessStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l p : ℕ),
    2 ≤ l → 1 ≤ p → p + 1 ≤ l → run.V3SmallStmt l p

/-- Piece of Proposition 4.11 for every run with its facts: under the rows at order `n`, the tilts
are members (`V3_1_stmt`). -/
@[expose] def VorticityTiltMemberStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ),
    run.V3_1_stmt H C n l p

/-- Piece of Proposition 4.11 for every run with its facts: the tilt members and the smallness give
the `sin φ_p` members (`V3_2_stmt`). -/
@[expose] def VorticitySinTiltMemberStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (C : CSeq) (n l p : ℕ),
    run.V3_2_stmt C n l p

/-- Piece of Proposition 4.11 for every run with its facts: the `sin φ_p` members give the `VOm`
members (`V3_4_stmt`). -/
@[expose] def VorticityRhsMemberStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ),
    run.V3_4_stmt H C n l p

/-- Piece of Proposition 4.11 for every run with its facts: the high-stage inequality `V3_7_stmt` of
the `E4` step. -/
@[expose] def VorticityHighStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l p : ℕ), 2 ≤ l → 1 ≤ p → p + 1 ≤ l →
    run.V3_7_stmt l p (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the low-stage inequality `V3_8_stmt` of
the `E4` step. -/
@[expose] def VorticityLowStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l p : ℕ), 2 ≤ l → 1 ≤ p → p + 1 ≤ l →
    run.V3_8_stmt l p (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E4` from the `VOm`
members and the two inequalities (`V3_9_stmt`). -/
@[expose] def VorticityRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ),
    run.V3_9_stmt H C n l p (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the member along a profile gives the
`VP` member (`V4_1_stmt`). -/
@[expose] def AmplitudeRhsMemberStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (e : ℕ → ℝ),
    run.V4_1_stmt H C n l q e

/-- Piece of Proposition 4.11 for every run with its facts: the high-stage inequality `V4_7_stmt` of
the `E3` step, for every profile. -/
@[expose] def AmplitudeHighStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 2 ≤ l → 1 ≤ q → q + 1 ≤ l →
    run.V4_7_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the low-stage inequality `V4_8_stmt` of
the `E3` step, for every profile. -/
@[expose] def AmplitudeLowStageStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (l q : ℕ), 2 ≤ l → 1 ≤ q → q + 1 ≤ l →
    run.V4_8_stmt l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E3` from the `VP`
members and the two inequalities (`V4_9_stmt`). -/
@[expose] def AmplitudeRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ),
    run.V4_9_stmt H C n l q (MasterPhi.rho (run.phiEnv))

/-- Piece of Proposition 4.11 for every run with its facts: during growth, and the blend for
`l ≤ 2`, the previous tilt is laddered with zero size (`V5GStmt`). -/
@[expose] def TiltGrowthStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (D : CSeq) (n l : ℕ),
    run.V5GStmt D n l

/-- Piece of Proposition 4.11 for every run with its facts: the first steer prescription is a member
with the profile constants (`V5_S1_1_stmt`). -/
@[expose] def FirstSteerPrescriptionMemberStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (n : ℕ),
    run.V5_S1_1_stmt n

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E5` in the first steer
(`V5_S1_2_stmt`). -/
@[expose] def TiltFirstSteerStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ),
    run.V5_S1_2_stmt H C n

/-- Piece of Proposition 4.11 for every run with its facts: the steer prescription of stage `l ≥ 2`
is a member (`V5Sl1Stmt`). -/
@[expose] def SteerPrescriptionMemberStatement : Prop :=
  ∀ (run : MasterRun), run.Facts → ∀ (n l : ℕ),
    run.V5Sl1Stmt n l

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E5` in the steer of
stage `l ≥ 2` (`V5SlStmt`). -/
@[expose] def TiltSteerStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V5SlStmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: the step for row `E5` in the blend of
stage `l ≥ 3` (`V5BlStmt`). -/
@[expose] def TiltBlendStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V5BlStmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: under the rows at order `n`, the
amplitude matrix bounds hold (`V6CoeffStmt`). -/
@[expose] def AmplitudeMatrixBoundStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V6CoeffStmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: the amplitude matrix bounds give row
`E6` for the top pair at order `n + 1` (`V6Stmt`). -/
@[expose] def TopPairRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V6Stmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: rows `E2zeta` and `E3` at order `n + 1`
give row `E7A` there (`V7AStmt`). -/
@[expose] def GradientAmplitudeRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V7AStmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: rows `E7theta` and `E7A` at order
`n + 1` give row `E7G` there (`V7GStmt`). -/
@[expose] def EffectiveGradientRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V7GStmt H C n l

/-- Piece of Proposition 4.11 for every run with its facts: rows `E7theta` and `E5` at order `n + 1`
give row `E7psi` there (`V7PsiStmt`). -/
@[expose] def StirringAngleRowStatement : Prop :=
  ∀ (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ),
    run.V7PsiStmt H C n l

end AffineCore
