/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Proofs.Leaves.GexpI1Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpI2Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpI3Rec
import AffineCore.Skeleton.Proofs.Leaves.GexpEigenRec
import AffineCore.Skeleton.Proofs.Leaves.GexpWindowRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN8
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN8
import AffineCore.Skeleton.Proofs.LemmaS.Lem413DRecoverOldClosed
import AffineCore.Skeleton.Proofs.Leaves.RbcFrameRec
import AffineCore.Skeleton.Construction.LemmaS.RbcLettersAux
import AffineCore.Skeleton.Proofs.Leaves.RbcOmTopRec
import AffineCore.Skeleton.Proofs.Leaves.SlopeBandTaRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenFitRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenHitsRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenInitBRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenInitGRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenInitSRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenLengths
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBCompactRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN8
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN9
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN8
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN9
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGCompactRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN8
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN1
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN2
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN7
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperRecN8
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSCompactRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN10
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN11
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN12
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN9
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN0
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN10
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN11
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN12
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN3
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN4
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN5
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN6
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN9
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRegularInputs
import AffineCore.Skeleton.Proofs.Leaves.LemSGenSignsMaxRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenSignsZeroRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenWfBRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenWfGRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenWfSRec

/-!
# The generic heads of the box record

We prove `GenHeadsRec`, that the box record `recordOf` has all twenty-one families of stage-schema
leaves of `Leaves.GenHeads`. The term lists the leaf proofs. The first nine growth boxes, ten blend
boxes and thirteen steer boxes get a leaf each, and the boxes of the older layers share the `_from`
leaves, joined by `family_of_fixed_and_from`.
-/

public section

namespace AffineCore.Leaves

/-- The box record `recordOf` has all generic heads. -/
theorem GenHeadsRec.proof : GenHeadsRec :=
  ⟨LemSGenRegularInputs.proof,
    LemSGenLengths.proof,
    LemSGenFitRec.proof,
    LemSGenWfGRec.proof,
    LemSGenWfBRec.proof,
    LemSGenWfSRec.proof,
    LemSGenInitGRec.proof,
    family_of_fixed_and_from 9
      (by
        intro n hn
        interval_cases n
        · exact GrowthPrevTiltLowerStatement.proof
        · exact GrowthTopTiltLowerStatement.proof
        · exact GrowthTopRelTiltLowerStatement.proof
        · exact GrowthPrevVorticityLowerStatement.proof
        · exact GrowthTopLengthLowerStatement.proof
        · exact GrowthPrevLogLengthDriftLowerStatement.proof
        · exact GrowthPrevGradientRatioLowerStatement.proof
        · exact (GrowthTopSlopeRatioLowerStatement.proof
              (GexpEigenRec.proof (GexpWindowRec.proof GexpI1Rec.proof
                GexpI2Rec.proof GexpI3Rec.proof)))
        · exact GrowthStirringAngleLowerStatement.proof)
      LemSGenRecoverGLowerFromRec.proof,
    family_of_fixed_and_from 9
      (by
        intro n hn
        interval_cases n
        · exact GrowthPrevTiltUpperStatement.proof
        · exact GrowthTopTiltUpperStatement.proof
        · exact GrowthTopRelTiltUpperStatement.proof
        · exact GrowthPrevVorticityUpperStatement.proof
        · exact GrowthTopLengthUpperStatement.proof
        · exact GrowthPrevLogLengthDriftUpperStatement.proof
        · exact GrowthPrevGradientRatioUpperStatement.proof
        · exact (GrowthTopSlopeRatioUpperStatement.proof
              (GexpEigenRec.proof (GexpWindowRec.proof GexpI1Rec.proof
                GexpI2Rec.proof GexpI3Rec.proof)))
        · exact GrowthStirringAngleUpperStatement.proof)
      LemSGenRecoverGUpperFromRec.proof,
    LemSGenRecoverGCompactRec.proof,
    LemSGenHitsRec.proof,
    LemSGenInitBRec.proof,
    family_of_fixed_and_from 10
      (by
        intro n hn
        interval_cases n
        · exact BlendPrevTiltLowerStatement.proof
        · exact BlendTopTiltLowerStatement.proof
            (BlendTopRelTiltUpperStatement.proof BlendPrevVorticityUpperStatement.proof
              BlendPrevVorticityLowerStatement.proof)
            (BlendTopRelTiltLowerStatement.proof BlendPrevVorticityUpperStatement.proof
              BlendPrevVorticityLowerStatement.proof)
        · exact BlendTopRelTiltLowerStatement.proof BlendPrevVorticityUpperStatement.proof
            BlendPrevVorticityLowerStatement.proof
        · exact BlendPrevVorticityLowerStatement.proof
        · exact BlendTopLogLengthDriftLowerStatement.proof
        · exact BlendPrevLogLengthDriftLowerStatement.proof
        · exact BlendPrevGradientRatioLowerStatement.proof
        · exact BlendTopAmplitudeLowerStatement.proof
        · exact BlendTopSlopeRatioLowerStatement.proof (SlopeBandTaRec.proof (GexpEigenRec.proof
            (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
        · exact BlendStirringAngleLowerStatement.proof)
      (LemSGenRecoverBLowerFromRec.proof LemmaS.OlderLayersDriftAlongStatement.proof),
    family_of_fixed_and_from 10
      (by
        intro n hn
        interval_cases n
        · exact BlendPrevTiltUpperStatement.proof
        · exact BlendTopTiltUpperStatement.proof
            (BlendTopRelTiltUpperStatement.proof BlendPrevVorticityUpperStatement.proof
              BlendPrevVorticityLowerStatement.proof)
            (BlendTopRelTiltLowerStatement.proof BlendPrevVorticityUpperStatement.proof
              BlendPrevVorticityLowerStatement.proof)
        · exact BlendTopRelTiltUpperStatement.proof BlendPrevVorticityUpperStatement.proof
            BlendPrevVorticityLowerStatement.proof
        · exact BlendPrevVorticityUpperStatement.proof
        · exact BlendTopLogLengthDriftUpperStatement.proof
        · exact BlendPrevLogLengthDriftUpperStatement.proof
        · exact BlendPrevGradientRatioUpperStatement.proof
        · exact BlendTopAmplitudeUpperStatement.proof
        · exact BlendTopSlopeRatioUpperStatement.proof (SlopeBandTaRec.proof (GexpEigenRec.proof
            (GexpWindowRec.proof GexpI1Rec.proof GexpI2Rec.proof GexpI3Rec.proof)))
        · exact BlendStirringAngleUpperStatement.proof)
      (LemSGenRecoverBUpperFromRec.proof LemmaS.OlderLayersDriftAlongStatement.proof),
    (LemSGenRecoverBCompactRec.proof Construction.LemmaS.RbcLettersAux.rbl_rbcLetters
              RbcOmTopRec.proof (RbcFrameRec.proof
                Construction.LemmaS.RbcLettersAux.rbl_rbcLetters RbcOmTopRec.proof)),
    LemSGenInitSRec.proof,
    family_of_fixed_and_from 13
      (by
        intro n hn
        interval_cases n
        · exact (SteerPrevTiltLowerStatement.proof SteerTopTiltLowerStatement.proof
              SteerTopRelTiltUpperStatement.proof)
        · exact SteerTopTiltLowerStatement.proof
        · exact SteerTopRelTiltLowerStatement.proof
        · exact (SteerPrevVorticityLowerStatement.proof SteerPrevNormVorticityLowerStatement.proof)
        · exact SteerTopLengthLowerStatement.proof
        · exact SteerPrevLogLengthDriftLowerStatement.proof
        · exact SteerPrevGradientRatioLowerStatement.proof
        · exact SteerTopLengthRatioLowerStatement.proof
        · exact SteerPrevNormVorticityLowerStatement.proof
        · exact SteerTopLengthRatioSharpLowerStatement.proof
        · exact SteerPrevNormVorticitySharpLowerStatement.proof
        · exact SteerTopAmplitudeLowerStatement.proof
        · exact SteerStirringAngleLowerStatement.proof)
      (LemSGenRecoverSLowerFromRec.proof LemmaS.OlderLayersDriftAlongStatement.proof),
    family_of_fixed_and_from 13
      (by
        intro n hn
        interval_cases n
        · exact (SteerPrevTiltUpperStatement.proof SteerTopTiltUpperStatement.proof
              SteerTopRelTiltLowerStatement.proof)
        · exact SteerTopTiltUpperStatement.proof
        · exact SteerTopRelTiltUpperStatement.proof
        · exact (SteerPrevVorticityUpperStatement.proof SteerPrevNormVorticityUpperStatement.proof)
        · exact SteerTopLengthUpperStatement.proof
        · exact SteerPrevLogLengthDriftUpperStatement.proof
        · exact SteerPrevGradientRatioUpperStatement.proof
        · exact SteerTopLengthRatioUpperStatement.proof
        · exact SteerPrevNormVorticityUpperStatement.proof
        · exact (SteerTopLengthRatioSharpUpperStatement.proof
              SteerTopLengthRatioUpperStatement.proof)
        · exact (SteerPrevNormVorticitySharpUpperStatement.proof
              SteerPrevNormVorticityUpperStatement.proof)
        · exact SteerTopAmplitudeUpperStatement.proof
        · exact SteerStirringAngleUpperStatement.proof)
      (LemSGenRecoverSUpperFromRec.proof LemmaS.OlderLayersDriftAlongStatement.proof),
    LemSGenRecoverSCompactRec.proof,
    LemSGenSignsZeroRec.proof,
    LemSGenSignsMaxRec.proof⟩

end AffineCore.Leaves
