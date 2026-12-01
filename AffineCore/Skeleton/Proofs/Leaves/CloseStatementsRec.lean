/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SignsClosedTerm

public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Proofs.Leaves.BoxFactsAtRec
import AffineCore.Skeleton.Proofs.Leaves.BoxSideSlotRec
import AffineCore.Skeleton.Proofs.Leaves.ConstsFactsOfLetters
import AffineCore.Skeleton.Proofs.Leaves.GenHeadsRec
import AffineCore.Skeleton.Proofs.Leaves.GenSchedSlotRec
import AffineCore.Skeleton.Proofs.Leaves.GexpI1Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpI2Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpI3Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpI4Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpEigenRec
import AffineCore.Skeleton.Proofs.Leaves.GexpGammaRec
import AffineCore.Skeleton.Proofs.Leaves.GexpHitTauOfGammaRec
import AffineCore.Skeleton.Proofs.Leaves.GexpTopPairRec
import AffineCore.Skeleton.Proofs.Leaves.GexpUstarRec
import AffineCore.Skeleton.Proofs.Leaves.GexpWindowAkRec
import AffineCore.Skeleton.Proofs.Leaves.GexpWindowRec
import AffineCore.Skeleton.Proofs.Leaves.GrowthPlantResidualRec
import AffineCore.Skeleton.Proofs.Leaves.GrowthPlantingSlotRec
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainAngles
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainErrors
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AmplitudeDrift
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionLength
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionVorticity
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionSlope
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionAmplitude
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionAngles
import AffineCore.Skeleton.Framework.StageAux.SteerMassHead
import AffineCore.Skeleton.Framework.StageAux.StepHiSlot
import AffineCore.Skeleton.Proofs.StageAnalysis.CovectorTransport
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates
import AffineCore.Skeleton.Proofs.StageAnalysis.PolarLaws
import AffineCore.Skeleton.Proofs.StageAnalysis.FeedbackForms
import AffineCore.Skeleton.Proofs.StageAnalysis.WedgeConservation
import AffineCore.Skeleton.Proofs.StageAnalysis.RelTiltLaws
import AffineCore.Skeleton.Proofs.StageAnalysis.FlowMapNormBound
import AffineCore.Skeleton.Proofs.StageAnalysis.FirstStageFrame
import AffineCore.Skeleton.Proofs.StageAnalysis.FirstStageGrowth
import AffineCore.Skeleton.Proofs.Leaves.SlopeBandTaRec
import AffineCore.Skeleton.Proofs.Leaves.BlendGainRec
import AffineCore.Skeleton.Proofs.Leaves.BlendRateSharpRec
import AffineCore.Skeleton.Proofs.Leaves.BlendTrackLettersRec
import AffineCore.Skeleton.Proofs.StageAnalysis.BlendStep
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthTight
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldFlowMaps
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldStrainMass
import AffineCore.Skeleton.Proofs.Leaves.TrackLettersRec
import AffineCore.Skeleton.Proofs.StageAnalysis.KframeBound
import AffineCore.Skeleton.Proofs.StageAnalysis.Accumulation
import AffineCore.Skeleton.Proofs.StageAnalysis.Causality
import AffineCore.Skeleton.Proofs.StageAnalysis.ClockStep
import AffineCore.Skeleton.Proofs.StageAnalysis.Closure
import AffineCore.Skeleton.Proofs.StageAnalysis.LandingValues
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainCoeffs
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDrift
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReduction
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerReductionModel
import AffineCore.Skeleton.Proofs.StageAnalysis.LayerIdentities
import AffineCore.Skeleton.Proofs.StageAnalysis.PsidotCeiling
import AffineCore.Skeleton.Proofs.StageAnalysis.Root
import AffineCore.Skeleton.Proofs.StageAnalysis.BlendBox
import AffineCore.Skeleton.Proofs.StageAnalysis.BlendGain
import AffineCore.Skeleton.Proofs.StageAnalysis.BlendTopPair
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthBox
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthStep
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthExact
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthHitBox
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthReach
import AffineCore.Skeleton.Proofs.StageAnalysis.GrowthTopPair
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldOlderLayers
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldLayerBelow
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldAngles
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldLengths
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTails
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldFrames
import AffineCore.Skeleton.Proofs.StageAnalysis.SteerPrescription
import AffineCore.Skeleton.Proofs.StageAnalysis.Witness

/-!
# The closed statements of Section 4

We prove `CloseStatementsRec`, the structure `Leaves.CloseStatements` of forty closed statements of
the stage analysis (Lemma 4.1, the steps G, B, S and H, Lemmas 4.13 and 4.14, the closure, root,
landing values, ceilings, witness, clock step, accumulation, frame bound and causality), by listing
their proofs.
-/

public section

namespace AffineCore.Leaves

/-- All closed statements of `Leaves.CloseStatements` hold. -/
theorem CloseStatementsRec.proof : CloseStatementsRec :=
  ⟨(StageAnalysis.LayerIdentitiesStatement.proof StageAnalysis.CovectorTransportStatement.proof
    StageAnalysis.TiltRatesStatement.proof
      StageAnalysis.PolarLawsStatement.proof
    StageAnalysis.FeedbackFormsStatement.proof
      StageAnalysis.WedgeConservationStatement.proof
    StageAnalysis.RelTiltLawsStatement.proof),
    (StageAnalysis.GrowthStepStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof
      (GexpWindowAkRec.proof GexpI1Rec.proof GexpI2Rec.proof
        GexpI3Rec.proof GexpI4Rec.proof)
      (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
      (GexpGammaRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
      (GexpUstarRec.proof (GexpWindowRec.proof GexpI1Rec.proof
        GexpI2Rec.proof GexpI3Rec.proof))
      (GexpEigenRec.proof (GexpWindowRec.proof GexpI1Rec.proof
        GexpI2Rec.proof GexpI3Rec.proof)) GexpTopPairRec.proof GexpHitTauOfGammaRec.proof),
    (StageAnalysis.GrowthExactStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (StageAnalysis.GrowthReachStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (StageAnalysis.GrowthTightStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof
      (GexpWindowAkRec.proof GexpI1Rec.proof GexpI2Rec.proof
        GexpI3Rec.proof GexpI4Rec.proof)
      (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
      (GexpGammaRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
      (GexpUstarRec.proof (GexpWindowRec.proof GexpI1Rec.proof
        GexpI2Rec.proof GexpI3Rec.proof))
      (GexpEigenRec.proof (GexpWindowRec.proof GexpI1Rec.proof
        GexpI2Rec.proof GexpI3Rec.proof)) GexpTopPairRec.proof GexpHitTauOfGammaRec.proof),
    (StageAnalysis.GrowthTopPairStatement.proof
      (StageAnalysis.GrowthTightStatement.proof GenHeadsRec.proof
        (BoxFactsAtRec.proof BoxSideSlotRec.proof
          (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
            GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
        GenSchedSlotRec.proof ConstsFactsOfLetters.proof
        (GexpWindowAkRec.proof GexpI1Rec.proof GexpI2Rec.proof
          GexpI3Rec.proof GexpI4Rec.proof)
        (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
        (GexpGammaRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)
        (GexpUstarRec.proof (GexpWindowRec.proof GexpI1Rec.proof
          GexpI2Rec.proof GexpI3Rec.proof))
        (GexpEigenRec.proof (GexpWindowRec.proof GexpI1Rec.proof
          GexpI2Rec.proof GexpI3Rec.proof)) GexpTopPairRec.proof
        GexpHitTauOfGammaRec.proof)),
    (StageAnalysis.GrowthBoxStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (StageAnalysis.GrowthHitBoxStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (StageAnalysis.BlendStepStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof
      (SlopeBandTaRec.proof (GexpEigenRec.proof
        (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
      BlendGainRec.proof TrackLettersRec.proof BlendTrackLettersRec.proof
      BlendRateSharpRec.proof),
    (StageAnalysis.BlendBoxStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof TrackLettersRec.proof),
    (StageAnalysis.BlendGainStatement.proof
      (StageAnalysis.BlendStepStatement.proof GenHeadsRec.proof
        (BoxFactsAtRec.proof BoxSideSlotRec.proof
          (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
            GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
        GenSchedSlotRec.proof ConstsFactsOfLetters.proof
        (SlopeBandTaRec.proof (GexpEigenRec.proof
          (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
        BlendGainRec.proof TrackLettersRec.proof BlendTrackLettersRec.proof
        BlendRateSharpRec.proof)),
    (StageAnalysis.BlendTopPairStatement.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    StageAnalysis.SteerPrescriptionStatement.proof,
    (StageAnalysis.SteerReductionStatement.proof StageAnalysis.SteerReductionAnglesStatement.proof
      (StageAnalysis.SteerReductionLengthStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof))
        (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof))
      StageAnalysis.SteerReductionVorticityStatement.proof
      (StageAnalysis.SteerReductionSlopeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof))
        (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof))
      (StageAnalysis.SteerReductionAmplitudeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof)))),
    (StageAnalysis.SteerReductionModelStatement.proof
      (StageAnalysis.SteerReductionLengthStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof))
        (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof))
      StageAnalysis.SteerReductionVorticityStatement.proof
      (StageAnalysis.SteerReductionSlopeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof))
        (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof))
      (StageAnalysis.SteerReductionAmplitudeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (StageAnalysis.OldStrainErrorsStatement.proof
              StageAnalysis.OldStrainAnglesStatement.proof)))),
    (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
      (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof)),
    StageAnalysis.OldStrainAnglesStatement.proof,
    (StageAnalysis.OldStrainErrorsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof),
    (StageAnalysis.OldStrainCoeffsStatement.proof StageAnalysis.OldStrainAnglesStatement.proof),
    StageAnalysis.OldStrainDriftStatement.proof,
    (StageAnalysis.ClosureClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (StageAnalysis.RootClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    StageAnalysis.LandingValuesClosed.proof,
    StageAnalysis.PsidotCeilingClosed.proof,
    Skeleton.StageAux.SteerMassHead.steerMasses_closed_of_head,
    StageAnalysis.WitnessClosed.proof,
    StageAnalysis.ClockStepClosed.proof,
    Skeleton.StageAux.StepHiSlot.holdAfterLandingStatement,
    StageAnalysis.HoldOlderLayersStatement.proof,
    StageAnalysis.HoldLayerBelowStatement.proof,
    StageAnalysis.HoldTimelineStatement.proof,
    StageAnalysis.HoldAnglesStatement.proof,
    StageAnalysis.HoldLengthsStatement.proof,
    StageAnalysis.HoldTailsStatement.proof,
    StageAnalysis.HoldStrainMassStatement.proof,
    StageAnalysis.HoldFlowMapsStatement.proof,
    (StageAnalysis.HoldFramesStatement.proof StageAnalysis.HoldStrainMassStatement.proof
      StageAnalysis.HoldFlowMapsStatement.proof),
    (StageAnalysis.AccumulationClosed.proof StageAnalysis.FirstStageGrowthStatement.proof),
    (StageAnalysis.KframeBoundClosed.proof StageAnalysis.FirstStageFrameStatement.proof
      StageAnalysis.FlowMapNormBoundStatement.proof),
    StageAnalysis.CausalityClosed.proof⟩

end AffineCore.Leaves
