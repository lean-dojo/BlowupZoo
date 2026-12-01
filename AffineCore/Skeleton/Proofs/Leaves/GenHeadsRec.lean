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
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevTiltLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopRelTiltLower
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevVorticityLower
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendTopRelTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevVorticityUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopTiltLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopRelTiltLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthRatioLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevNormVorticityLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopRelTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevNormVorticityUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.OlderLayersDriftAlong
import AffineCore.Skeleton.Proofs.Leaves.RbcFrameRec
import AffineCore.Skeleton.Construction.StageAnalysis.RbcLettersAux
import AffineCore.Skeleton.Proofs.Leaves.RbcOmTopRec
import AffineCore.Skeleton.Proofs.Leaves.SlopeBandTaRec
import AffineCore.Skeleton.Proofs.Leaves.PhasesFit
import AffineCore.Skeleton.Proofs.Leaves.GrowthHitsTarget
import AffineCore.Skeleton.Proofs.Leaves.BlendInit
import AffineCore.Skeleton.Proofs.Leaves.GrowthInit
import AffineCore.Skeleton.Proofs.Leaves.SteerInit
import AffineCore.Skeleton.Proofs.Leaves.PhaseLengths
import AffineCore.Skeleton.Proofs.Leaves.BlendCompact
import AffineCore.Skeleton.Proofs.Leaves.BlendOlderLayersLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopTiltLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopLogLengthDriftLower
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevLogLengthDriftLower
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevGradientRatioLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopAmplitudeLower
import AffineCore.Skeleton.Proofs.Leaves.BlendTopSlopeRatioLower
import AffineCore.Skeleton.Proofs.Leaves.BlendStirringAngleLower
import AffineCore.Skeleton.Proofs.Leaves.BlendOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendTopTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendTopLogLengthDriftUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevLogLengthDriftUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevGradientRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendTopAmplitudeUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendTopSlopeRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.BlendStirringAngleUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthCompact
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevTiltLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopTiltLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopRelTiltLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevVorticityLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopLengthLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevLogLengthDriftLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevGradientRatioLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopSlopeRatioLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthStirringAngleLower
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopRelTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevVorticityUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopLengthUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevLogLengthDriftUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthPrevGradientRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthTopSlopeRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthStirringAngleUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerCompact
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevTiltLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevNormVorticitySharpLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopAmplitudeLower
import AffineCore.Skeleton.Proofs.Leaves.SteerStirringAngleLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevVorticityLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevLogLengthDriftLower
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevGradientRatioLower
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthRatioSharpLower
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevTiltUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevNormVorticitySharpUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopAmplitudeUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerStirringAngleUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevVorticityUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevLogLengthDriftUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevGradientRatioUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerTopLengthRatioSharpUpper
import AffineCore.Skeleton.Proofs.Leaves.RegularInputs
import AffineCore.Skeleton.Proofs.Leaves.LandingNonnegAtMax
import AffineCore.Skeleton.Proofs.Leaves.LandingNegAtZero
import AffineCore.Skeleton.Proofs.Leaves.BlendBoxesWellFormed
import AffineCore.Skeleton.Proofs.Leaves.GrowthBoxesWellFormed
import AffineCore.Skeleton.Proofs.Leaves.SteerBoxesWellFormed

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
  ⟨RegularInputsStatement.proof,
    PhaseLengthsStatement.proof,
    PhasesFitStatement.proof,
    GrowthBoxesWellFormedStatement.proof,
    BlendBoxesWellFormedStatement.proof,
    SteerBoxesWellFormedStatement.proof,
    GrowthInitStatement.proof,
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
      GrowthOlderLayersLowerStatement.proof,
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
      GrowthOlderLayersUpperStatement.proof,
    GrowthCompactStatement.proof,
    GrowthHitsTargetStatement.proof,
    BlendInitStatement.proof,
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
      (BlendOlderLayersLowerStatement.proof StageAnalysis.OlderLayersDriftAlongStatement.proof),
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
      (BlendOlderLayersUpperStatement.proof StageAnalysis.OlderLayersDriftAlongStatement.proof),
    (BlendCompactStatement.proof Construction.StageAnalysis.RbcLettersAux.rbl_rbcLetters
              RbcOmTopRec.proof (RbcFrameRec.proof
                Construction.StageAnalysis.RbcLettersAux.rbl_rbcLetters RbcOmTopRec.proof)),
    SteerInitStatement.proof,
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
      (SteerOlderLayersLowerStatement.proof StageAnalysis.OlderLayersDriftAlongStatement.proof),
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
      (SteerOlderLayersUpperStatement.proof StageAnalysis.OlderLayersDriftAlongStatement.proof),
    SteerCompactStatement.proof,
    LandingNegAtZeroStatement.proof,
    LandingNonnegAtMaxStatement.proof⟩

end AffineCore.Leaves
