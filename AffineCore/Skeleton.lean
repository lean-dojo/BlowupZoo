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
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C11
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C2
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C3
import AffineCore.Skeleton.Proofs.LemmaS.Lem415MuWindow

import AffineCore.Skeleton.Framework.Limit
import AffineCore.Skeleton.Proofs.Leaves.CloseHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.CloseStatementsRec
import AffineCore.Skeleton.Proofs.Leaves.ExportHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.StandingRec
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C1
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C10
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C12
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C13
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C14
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C4
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C5
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C6
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C7
import AffineCore.Skeleton.Proofs.LemmaS.Lem415C8
import AffineCore.Skeleton.Proofs.LemmaS.Lem415EndSign
import AffineCore.Skeleton.Proofs.LemmaS.Lem415LandingGain
import AffineCore.Skeleton.Proofs.LemmaS.Lem415LandingW
import AffineCore.Skeleton.Proofs.LemmaS.Lem415RhoSteer
import AffineCore.Skeleton.Proofs.LemmaS.Lem415SteerMass
public import AffineCore.Skeleton.Proofs.LemmaS.LemS
import AffineCore.Skeleton.Proofs.LemmaS.LemSBase
import AffineCore.Skeleton.Proofs.LemmaS.LemSStep
import AffineCore.Skeleton.Proofs.LemmaS.ModelLinksInhabited
import AffineCore.Skeleton.Proofs.LemmaS.SmallEnoughInhabited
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
`AffineCore.LemmaS.LemS`: for small `ε` and large `N₁` no step of the protocol falls back to its
default, and the readout has every fact that the later steps use.

## Main results

* `AffineCore.LemmaS.LemS.proof`: for valid windows and an admissible design compatible with them
  there is a cap `ε₀` such that for every `ε ≤ ε₀`, every large enough `N₁` and every admissible
  derivative count, no step of the protocol falls back to its default and the readout satisfies
  all of `AffineCore.LemmaS.LemmaSFacts`.
* `AffineCore.Skeleton.closed`: `AffineCore.LemmaS.LemS`, from the leaves of this step.

## How it works

The proof is an induction over the stages: `AffineCore.LemmaS.LemSBase.proof` starts it,
`AffineCore.LemmaS.LemSStep.proof` passes from one stage to the next, and
`AffineCore.LemmaS.factsUpTo_of_base_step` combines the two. One stage is described abstractly by
`AffineCore.Protocol.StageSetup.StageLeaves`, whose `conclusions` are the facts that a stage hands
to the next one; the leaves in `AffineCore/Skeleton/Proofs/Leaves` (for example
`AffineCore.Leaves.StandingRec.proof` and `AffineCore.Leaves.BoxFactsAtRec.proof`) prove them for
the protocol. Each phase of a stage is controlled by a bootstrap on the equations of the stage
field, with the ODE toolkit of `AffineCore/Framework/ODE`. The kick strength is the least root of
the landing function; its existence and its bounds come from a reduced model of the kick and the
ramp, the `AffineCore.LemmaS.Reduced*` statements (for example
`AffineCore.LemmaS.ReducedKickStrengthStatement.proof`).
`AffineCore.LemmaS.ModelLinksInhabited.proof` and `AffineCore.LemmaS.SmallEnoughInhabited.proof`
show that the conditions that link the reduced model to the stages and the smallness conditions on
`ε` can be met.

## What it takes and what the later steps use

It uses the protocol, the windows and the schedule of `AffineCore.Design`. `AffineCore.Gauge` uses
the readout facts of this step (`AffineCore.LemmaS.FeedbackFormsStatement.proof`,
`AffineCore.LemmaS.PolarLawsStatement.proof`, `AffineCore.LemmaS.WedgeConservationStatement.proof`,
`AffineCore.LemmaS.RelTiltLawsStatement.proof`) and the schedule facts
(`AffineCore.ScheduleFactsClosed.proof`, `AffineCore.SchedS1Closed.proof` and the other `SchedS`
rows), and `AffineCore.Assembly` uses `AffineCore.LemmaS.LemS`.
-/

public section

namespace AffineCore

/-- The closing result of the skeleton step: `LemmaS.LemS`, from `LemmaS.LemS.proof` applied to the
leaves of the stage induction and to the reduced model of the kick and the ramp. -/
theorem Skeleton.closed : LemmaS.LemS := by
  have boxSideSlot := Leaves.BoxSideSlotRec.proof
  have reducedRampSlopeUpper := LemmaS.ReducedRampSlopeUpperStatement.proof
    LemmaS.ReducedSteerCoeffBoundsStatement.proof
  have reducedKickSlopeAntitone := LemmaS.ReducedKickSlopeAntitoneStatement.proof
    LemmaS.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper
  have reducedKickStrength := LemmaS.ReducedKickStrengthStatement.proof
    LemmaS.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper reducedKickSlopeAntitone
  have reducedKickGain := LemmaS.ReducedKickGainStatement.proof reducedKickSlopeAntitone
  have lemS := LemmaS.LemS.proof LemmaS.factsUpTo_of_base_step LemmaS.LemSBase.proof
    (LemmaS.LemSStep.proof Leaves.GenHeadsRec.proof
      (Leaves.StandingRec.proof
        (Leaves.BoxFactsAtRec.proof boxSideSlot
          (Leaves.GrowthPlantingSlotRec.proof boxSideSlot Leaves.GenSchedSlotRec.proof
            Leaves.ConstsFactsOfLetters.proof Leaves.GrowthPlantResidualRec.proof))
        Leaves.GenSchedSlotRec.proof Leaves.ConstsFactsOfLetters.proof)
      Leaves.ExportHeadsRec.proof Leaves.CloseHeadsRec.proof Leaves.CloseStatementsRec.proof)
    LemmaS.ModelLinksInhabited.proof LemmaS.SmallEnoughInhabited.proof ScheduleFactsClosed.proof
    (LemmaS.ReducedLandedVorticityStatement.proof LemmaS.ReducedRampVorticityLowerStatement.proof
      LemmaS.ReducedKickVorticityUpperStatement.proof LemmaS.ReducedKickLengthBoundsStatement.proof
      reducedKickStrength)
    (LemmaS.ReducedLogLengthStatement.proof LemmaS.ReducedRampLengthLowerStatement.proof
      (LemmaS.ReducedRampLengthUpperStatement.proof LemmaS.ReducedRampVorticityUpperStatement.proof)
      LemmaS.ReducedKickLengthBoundsStatement.proof)
    (LemmaS.ReducedSteerGainStatement.proof LemmaS.ReducedSteerCoeffBoundsStatement.proof
      LemmaS.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper
      (LemmaS.ReducedRampGainStatement.proof LemmaS.ReducedSteerCoeffBoundsStatement.proof
        LemmaS.ReducedRampSlopeLowerStatement.proof reducedRampSlopeUpper)
      reducedKickGain)
    reducedKickStrength
    (LemmaS.ReducedLandingSignsStatement.proof LemmaS.ReducedRampSlopeLowerStatement.proof
      reducedRampSlopeUpper reducedKickSlopeAntitone)
    LemmaS.ReducedRampVorticityLowerStatement.proof LemmaS.ReducedRampLengthLowerStatement.proof
    LemmaS.ReducedRampVorticityUpperStatement.proof LemmaS.ReducedSteerCoeffBoundsStatement.proof
    reducedRampSlopeUpper LemmaS.ReducedKickVorticityMonoStatement.proof
    LemmaS.ReducedKickVorticityUpperStatement.proof LemmaS.ReducedKickLengthBoundsStatement.proof
    reducedKickSlopeAntitone reducedKickGain
    (LemmaS.ReducedSteerMassStatement.proof LemmaS.ReducedRampVorticityLowerStatement.proof
      LemmaS.ReducedRampVorticityUpperStatement.proof LemmaS.ReducedSteerCoeffBoundsStatement.proof)
  exact lemS

end AffineCore
