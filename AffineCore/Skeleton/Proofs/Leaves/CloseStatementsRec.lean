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
import AffineCore.Skeleton.Proofs.LemmaS.Lem413AClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem413BClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem413DRecoverClosed.AmplitudeDrift
import AffineCore.Skeleton.Proofs.LemmaS.Lem414M1Closed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414M2Closed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414M3Closed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414M4Closed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414R0Closed
import AffineCore.Skeleton.Framework.StageAux.SteerMassHead
import AffineCore.Skeleton.Framework.StageAux.StepHiSlot
import AffineCore.Skeleton.Proofs.LemmaS.Lem41IClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41IiClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41IiiClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41IvClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41VClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41ViClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem44C
import AffineCore.Skeleton.Proofs.LemmaS.FirstStageFrame
import AffineCore.Skeleton.Proofs.LemmaS.FirstStageGrowth
import AffineCore.Skeleton.Proofs.Leaves.SlopeBandTaRec
import AffineCore.Skeleton.Proofs.Leaves.StepBGainRec
import AffineCore.Skeleton.Proofs.Leaves.StepBRateSharpRec
import AffineCore.Skeleton.Proofs.Leaves.StepBTrackLettersRec
import AffineCore.Skeleton.Proofs.LemmaS.StepBClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGTightClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHViiiFrameClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHViiiMassClosed
import AffineCore.Skeleton.Proofs.Leaves.TrackLettersRec
import AffineCore.Skeleton.Proofs.LemmaS.KframeBoundClosed
import AffineCore.Skeleton.Proofs.LemmaS.AccumulationClosed
import AffineCore.Skeleton.Proofs.LemmaS.CausalityClosed
import AffineCore.Skeleton.Proofs.LemmaS.ClockStepClosed
import AffineCore.Skeleton.Proofs.LemmaS.ClosureClosed
import AffineCore.Skeleton.Proofs.LemmaS.LandingValuesClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem413CClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem413DClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414Closed
import AffineCore.Skeleton.Proofs.LemmaS.Lem414ModelClosed
import AffineCore.Skeleton.Proofs.LemmaS.Lem41Closed
import AffineCore.Skeleton.Proofs.LemmaS.PsidotCeilingClosed
import AffineCore.Skeleton.Proofs.LemmaS.RootClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepBBoxClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepBGainClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepBTopPairClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGBoxClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGExactClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGHitBoxClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGReachClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepGTopClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHIiClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHIiiClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHIvClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHVClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHViClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHViiClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepHViiiClosed
import AffineCore.Skeleton.Proofs.LemmaS.StepSClosed
import AffineCore.Skeleton.Proofs.LemmaS.WitnessClosed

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
  ⟨(LemmaS.LayerIdentitiesStatement.proof LemmaS.CovectorTransportStatement.proof
    LemmaS.TiltRatesStatement.proof
      LemmaS.PolarLawsStatement.proof
    LemmaS.FeedbackFormsStatement.proof
      LemmaS.WedgeConservationStatement.proof
    LemmaS.RelTiltLawsStatement.proof),
    (LemmaS.StepGClosed.proof GenHeadsRec.proof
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
    (LemmaS.StepGExactClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (LemmaS.StepGReachClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (LemmaS.StepGTightClosed.proof GenHeadsRec.proof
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
    (LemmaS.StepGTopClosed.proof
      (LemmaS.StepGTightClosed.proof GenHeadsRec.proof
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
    (LemmaS.StepGBoxClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (LemmaS.StepGHitBoxClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (LemmaS.StepBClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof
      (SlopeBandTaRec.proof (GexpEigenRec.proof
        (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
      StepBGainRec.proof TrackLettersRec.proof StepBTrackLettersRec.proof
      StepBRateSharpRec.proof),
    (LemmaS.StepBBoxClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof TrackLettersRec.proof),
    (LemmaS.StepBGainClosed.proof
      (LemmaS.StepBClosed.proof GenHeadsRec.proof
        (BoxFactsAtRec.proof BoxSideSlotRec.proof
          (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
            GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
        GenSchedSlotRec.proof ConstsFactsOfLetters.proof
        (SlopeBandTaRec.proof (GexpEigenRec.proof
          (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
        StepBGainRec.proof TrackLettersRec.proof StepBTrackLettersRec.proof
        StepBRateSharpRec.proof)),
    (LemmaS.StepBTopPairClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    LemmaS.StepSClosed.proof,
    (LemmaS.SteerReductionStatement.proof LemmaS.SteerReductionAnglesStatement.proof
      (LemmaS.SteerReductionLengthStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
        (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
      LemmaS.SteerReductionVorticityStatement.proof
      (LemmaS.SteerReductionSlopeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
        (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
      (LemmaS.SteerReductionAmplitudeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof)))),
    (LemmaS.SteerReductionModelStatement.proof
      (LemmaS.SteerReductionLengthStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
        (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
      LemmaS.SteerReductionVorticityStatement.proof
      (LemmaS.SteerReductionSlopeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
        (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof))
      (LemmaS.SteerReductionAmplitudeStatement.proof
        (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
          (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof)))),
    (Skeleton.StageAux.SignsClosedTerm.steerReductionSignsStatement_of_oldStrainErrors
      (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof)),
    LemmaS.OldStrainAnglesStatement.proof,
    (LemmaS.OldStrainErrorsStatement.proof LemmaS.OldStrainAnglesStatement.proof),
    (LemmaS.OldStrainCoeffsStatement.proof LemmaS.OldStrainAnglesStatement.proof),
    LemmaS.OldStrainDriftStatement.proof,
    (LemmaS.ClosureClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    (LemmaS.RootClosed.proof GenHeadsRec.proof
      (BoxFactsAtRec.proof BoxSideSlotRec.proof
        (GrowthPlantingSlotRec.proof BoxSideSlotRec.proof
          GenSchedSlotRec.proof ConstsFactsOfLetters.proof GrowthPlantResidualRec.proof))
      GenSchedSlotRec.proof ConstsFactsOfLetters.proof),
    LemmaS.LandingValuesClosed.proof,
    LemmaS.PsidotCeilingClosed.proof,
    Skeleton.StageAux.SteerMassHead.steerMasses_closed_of_head,
    LemmaS.WitnessClosed.proof,
    LemmaS.ClockStepClosed.proof,
    Skeleton.StageAux.StepHiSlot.holdAfterLandingStatement,
    LemmaS.HoldOlderLayersStatement.proof,
    LemmaS.HoldLayerBelowStatement.proof,
    LemmaS.HoldTimelineStatement.proof,
    LemmaS.HoldAnglesStatement.proof,
    LemmaS.HoldLengthsStatement.proof,
    LemmaS.HoldTailsStatement.proof,
    LemmaS.HoldStrainMassStatement.proof,
    LemmaS.HoldFlowMapsStatement.proof,
    (LemmaS.HoldFramesStatement.proof LemmaS.HoldStrainMassStatement.proof
      LemmaS.HoldFlowMapsStatement.proof),
    (LemmaS.AccumulationClosed.proof LemmaS.FirstStageGrowthStatement.proof),
    (LemmaS.KframeBoundClosed.proof LemmaS.FirstStageFrameStatement.proof
      LemmaS.FlowMapNormBoundStatement.proof),
    LemmaS.CausalityClosed.proof⟩

end AffineCore.Leaves
