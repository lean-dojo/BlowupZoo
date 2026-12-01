/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Proofs.Leaves.BoxFactsAtRec
import AffineCore.Skeleton.Proofs.Leaves.BoxSideSlotRec
import AffineCore.Skeleton.Proofs.Leaves.ConstsFactsOfLetters
import AffineCore.Skeleton.Proofs.Leaves.GenHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.GenSchedSlotRec
import AffineCore.Skeleton.Proofs.Leaves.GrowthPlantResidualRec
import AffineCore.Skeleton.Proofs.Leaves.GrowthPlantingSlotRec
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickVorticityUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampLengthLower
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampVorticityUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickStrength

import AffineCore.Skeleton.Framework.Limit
import AffineCore.Skeleton.Proofs.Leaves.CloseHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.CloseStatementsRec
import AffineCore.Skeleton.Proofs.Leaves.ExportHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.StandingRec
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampVorticityLower
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickVorticityMono
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickLengthBounds
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickSlopeAntitone
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickGain
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampLengthUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedSteerCoeffBounds
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampSlopeLower
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampSlopeUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampGain
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedLandingSigns
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedSteerGain
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedLandedVorticity
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedLogLength
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedSteerMass
public import AffineCore.Skeleton.Proofs.StageAnalysis
import AffineCore.Skeleton.Proofs.StageAnalysis.InductionBase
import AffineCore.Skeleton.Proofs.StageAnalysis.InductionStep
import AffineCore.Skeleton.Proofs.StageAnalysis.ModelLinksInhabited
import AffineCore.Skeleton.Proofs.StageAnalysis.SmallEnoughInhabited
import AffineCore.Skeleton.Proofs.SchedS10Closed
import AffineCore.Skeleton.Proofs.SchedS11Closed
import AffineCore.Skeleton.Proofs.SchedS13Closed
import AffineCore.Skeleton.Proofs.SchedS1Closed
import AffineCore.Skeleton.Proofs.SchedS3Closed
import AffineCore.Skeleton.Proofs.SchedS5Closed
import AffineCore.Skeleton.Proofs.SchedS8Closed
import AffineCore.Skeleton.Proofs.SchedS9Closed
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed
import AffineCore.Skeleton.Statement.StdHypS

/-!
# Skeleton: the stage protocol runs without defaults

The skeleton is the sequence of stage states that the stage protocol produces from a design: at
each stage the state evolves by the field `AffineCore.StageField.fieldWith` through a growth, a
blend and a steer phase, and a kick lands its vorticity amplitude at zero. This step proves
`AffineCore.StageAnalysis.Statement`: for small `ε` and large `N₁` no step of the protocol falls
back to its default, and the readout has every fact that the later steps use.

## Main results

* `AffineCore.StageAnalysis.Statement.proof`: for valid windows and an admissible design compatible
  with them there is a cap `ε₀` such that for every `ε ≤ ε₀`, every large enough `N₁` and every
  admissible derivative count, no step of the protocol falls back to its default and the readout
  satisfies all of `AffineCore.StageAnalysis.ReadoutFacts`.
* `AffineCore.Skeleton.closed`: `AffineCore.StageAnalysis.Statement`, from the leaves of this step.

## How it works

The proof is an induction over the stages: `AffineCore.StageAnalysis.InductionBase.proof` starts it,
`AffineCore.StageAnalysis.InductionStep.proof` passes from one stage to the next, and
`AffineCore.StageAnalysis.factsUpTo_of_base_step` combines the two. One stage is described
abstractly by `AffineCore.Protocol.StageSetup.StageLeaves`, whose `conclusions` are the facts that a
stage hands to the next one; the leaves in `AffineCore/Skeleton/Proofs/Leaves` (for example
`AffineCore.Leaves.StandingRec.proof` and `AffineCore.Leaves.BoxFactsAtRec.proof`) prove them for
the protocol. Each phase of a stage is controlled by a bootstrap on the equations of the stage
field, with the ODE toolkit of `AffineCore/Framework/ODE`. The kick strength is the least root of
the landing function; its existence and its bounds come from a reduced model of the kick and the
ramp, the `AffineCore.StageAnalysis.Reduced*` statements (for example
`AffineCore.StageAnalysis.ReducedKickStrengthStatement.proof`).
`AffineCore.StageAnalysis.ModelLinksInhabited.proof` and
`AffineCore.StageAnalysis.SmallEnoughInhabited.proof` show that the conditions that link the reduced
model to the stages and the smallness conditions on `ε` can be met.

## What it takes and what the later steps use

It uses the protocol, the windows and the schedule of `AffineCore.Design`. `AffineCore.Gauge` uses
the readout facts of this step (`AffineCore.StageAnalysis.FeedbackFormsStatement.proof`,
`AffineCore.StageAnalysis.PolarLawsStatement.proof`,
`AffineCore.StageAnalysis.WedgeConservationStatement.proof`,
`AffineCore.StageAnalysis.RelTiltLawsStatement.proof`) and the schedule facts
(`AffineCore.ScheduleFactsClosed.proof`, `AffineCore.SchedS1Closed.proof` and the other `SchedS`
rows), and `AffineCore.Assembly` uses `AffineCore.StageAnalysis.Statement`.
-/

public section

namespace AffineCore

/-- The closing result of the skeleton step: `StageAnalysis.Statement`, from
`StageAnalysis.Statement.proof` applied to the leaves of the stage induction and to the reduced
model of the kick and the ramp. -/
theorem Skeleton.closed : StageAnalysis.Statement := by
  have boxSideSlot := Leaves.BoxSideSlotRec.proof
  have reducedRampSlopeUpper := StageAnalysis.ReducedRampSlopeUpperStatement.proof
    StageAnalysis.ReducedSteerCoeffBoundsStatement.proof
  have reducedKickSlopeAntitone := StageAnalysis.ReducedKickSlopeAntitoneStatement.proof
    StageAnalysis.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper
  have reducedKickStrength := StageAnalysis.ReducedKickStrengthStatement.proof
    StageAnalysis.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper
        reducedKickSlopeAntitone
  have reducedKickGain := StageAnalysis.ReducedKickGainStatement.proof reducedKickSlopeAntitone
  have lemS := StageAnalysis.Statement.proof StageAnalysis.factsUpTo_of_base_step
      StageAnalysis.InductionBase.proof
    (StageAnalysis.InductionStep.proof Leaves.GenHeadsRec.proof
      (Leaves.StandingRec.proof
        (Leaves.BoxFactsAtRec.proof boxSideSlot
          (Leaves.GrowthPlantingSlotRec.proof boxSideSlot Leaves.GenSchedSlotRec.proof
            Leaves.ConstsFactsOfLetters.proof Leaves.GrowthPlantResidualRec.proof))
        Leaves.GenSchedSlotRec.proof Leaves.ConstsFactsOfLetters.proof)
      Leaves.ExportHeadsRec.proof Leaves.CloseHeadsRec.proof Leaves.CloseStatementsRec.proof)
    StageAnalysis.ModelLinksInhabited.proof StageAnalysis.SmallEnoughInhabited.proof
        ScheduleFactsClosed.proof
    (StageAnalysis.ReducedLandedVorticityStatement.proof
        StageAnalysis.ReducedRampVorticityLowerStatement.proof
      StageAnalysis.ReducedKickVorticityUpperStatement.proof
          StageAnalysis.ReducedKickLengthBoundsStatement.proof
      reducedKickStrength)
    (StageAnalysis.ReducedLogLengthStatement.proof
        StageAnalysis.ReducedRampLengthLowerStatement.proof
      (StageAnalysis.ReducedRampLengthUpperStatement.proof
          StageAnalysis.ReducedRampVorticityUpperStatement.proof)
      StageAnalysis.ReducedKickLengthBoundsStatement.proof)
    (StageAnalysis.ReducedSteerGainStatement.proof
        StageAnalysis.ReducedSteerCoeffBoundsStatement.proof
      StageAnalysis.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper
      (StageAnalysis.ReducedRampGainStatement.proof
          StageAnalysis.ReducedSteerCoeffBoundsStatement.proof
        StageAnalysis.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper)
      reducedKickGain)
    reducedKickStrength
    (StageAnalysis.ReducedLandingSignsStatement.proof
        StageAnalysis.ReducedRampSlopeLowerStatement.proof
      reducedRampSlopeUpper reducedKickSlopeAntitone)
    StageAnalysis.ReducedRampVorticityLowerStatement.proof
        StageAnalysis.ReducedRampLengthLowerStatement.proof
    StageAnalysis.ReducedRampVorticityUpperStatement.proof
        StageAnalysis.ReducedSteerCoeffBoundsStatement.proof
    reducedRampSlopeUpper StageAnalysis.ReducedKickVorticityMonoStatement.proof
    StageAnalysis.ReducedKickVorticityUpperStatement.proof
        StageAnalysis.ReducedKickLengthBoundsStatement.proof
    reducedKickSlopeAntitone reducedKickGain
    (StageAnalysis.ReducedSteerMassStatement.proof
        StageAnalysis.ReducedRampVorticityLowerStatement.proof
      StageAnalysis.ReducedRampVorticityUpperStatement.proof
          StageAnalysis.ReducedSteerCoeffBoundsStatement.proof)
  exact lemS

end AffineCore
