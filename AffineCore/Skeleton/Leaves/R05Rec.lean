/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05

/-!
# The leaves for the box record of the construction

Each generic leaf of Lemma S specialised to the box record `recordOf`. The box recoveries get one
leaf per box: the first nine growth boxes, the first ten blend boxes and the first thirteen steer
boxes have their own lower and upper leaves (such as `GrowthPrevTiltLowerStatement`), and the boxes
of the older layers, from those indices on, share one leaf each (such as
`GrowthOlderLayersLowerStatement`). The modules of `AffineCore/Proofs/Leaves` prove each of these
propositions `X` as `X.proof`.
-/

public section

namespace AffineCore
namespace Leaves

/-- The generic leaf `GenFit` for `recordOf`. -/
@[expose] def PhasesFitStatement : Prop := GenFit recordOf

/-- The generic leaf `GenWfG` for `recordOf`. -/
@[expose] def GrowthBoxesWellFormedStatement : Prop := GenWfG recordOf

/-- The generic leaf `GenWfB` for `recordOf`. -/
@[expose] def BlendBoxesWellFormedStatement : Prop := GenWfB recordOf

/-- The generic leaf `GenWfS` for `recordOf`. -/
@[expose] def SteerBoxesWellFormedStatement : Prop := GenWfS recordOf

/-- The generic leaf `GenInitG` for `recordOf`. -/
@[expose] def GrowthInitStatement : Prop := GenInitG recordOf

/-- The lower recovery leaf of growth box `0` for `recordOf`. -/
@[expose] def GrowthPrevTiltLowerStatement : Prop := GenRecoverGLower recordOf 0

/-- The lower recovery leaf of growth box `1` for `recordOf`. -/
@[expose] def GrowthTopTiltLowerStatement : Prop := GenRecoverGLower recordOf 1

/-- The lower recovery leaf of growth box `2` for `recordOf`. -/
@[expose] def GrowthTopRelTiltLowerStatement : Prop := GenRecoverGLower recordOf 2

/-- The lower recovery leaf of growth box `3` for `recordOf`. -/
@[expose] def GrowthPrevVorticityLowerStatement : Prop := GenRecoverGLower recordOf 3

/-- The lower recovery leaf of growth box `4` for `recordOf`. -/
@[expose] def GrowthTopLengthLowerStatement : Prop := GenRecoverGLower recordOf 4

/-- The lower recovery leaf of growth box `5` for `recordOf`. -/
@[expose] def GrowthPrevLogLengthDriftLowerStatement : Prop := GenRecoverGLower recordOf 5

/-- The lower recovery leaf of growth box `6` for `recordOf`. -/
@[expose] def GrowthPrevGradientRatioLowerStatement : Prop := GenRecoverGLower recordOf 6

/-- The lower recovery leaf of growth box `7` for `recordOf`. -/
@[expose] def GrowthTopSlopeRatioLowerStatement : Prop := GenRecoverGLower recordOf 7

/-- The lower recovery leaf of growth box `8` for `recordOf`. -/
@[expose] def GrowthStirringAngleLowerStatement : Prop := GenRecoverGLower recordOf 8

/-- The upper recovery leaf of growth box `0` for `recordOf`. -/
@[expose] def GrowthPrevTiltUpperStatement : Prop := GenRecoverGUpper recordOf 0

/-- The upper recovery leaf of growth box `1` for `recordOf`. -/
@[expose] def GrowthTopTiltUpperStatement : Prop := GenRecoverGUpper recordOf 1

/-- The upper recovery leaf of growth box `2` for `recordOf`. -/
@[expose] def GrowthTopRelTiltUpperStatement : Prop := GenRecoverGUpper recordOf 2

/-- The upper recovery leaf of growth box `3` for `recordOf`. -/
@[expose] def GrowthPrevVorticityUpperStatement : Prop := GenRecoverGUpper recordOf 3

/-- The upper recovery leaf of growth box `4` for `recordOf`. -/
@[expose] def GrowthTopLengthUpperStatement : Prop := GenRecoverGUpper recordOf 4

/-- The upper recovery leaf of growth box `5` for `recordOf`. -/
@[expose] def GrowthPrevLogLengthDriftUpperStatement : Prop := GenRecoverGUpper recordOf 5

/-- The upper recovery leaf of growth box `6` for `recordOf`. -/
@[expose] def GrowthPrevGradientRatioUpperStatement : Prop := GenRecoverGUpper recordOf 6

/-- The upper recovery leaf of growth box `7` for `recordOf`. -/
@[expose] def GrowthTopSlopeRatioUpperStatement : Prop := GenRecoverGUpper recordOf 7

/-- The upper recovery leaf of growth box `8` for `recordOf`. -/
@[expose] def GrowthStirringAngleUpperStatement : Prop := GenRecoverGUpper recordOf 8

/-- The generic leaf `GenRecoverGCompact` for `recordOf`. -/
@[expose] def GrowthCompactStatement : Prop := GenRecoverGCompact recordOf

/-- The generic leaf `GenHits` for `recordOf`. -/
@[expose] def GrowthHitsTargetStatement : Prop := GenHits recordOf

/-- The generic leaf `GenInitB` for `recordOf`. -/
@[expose] def BlendInitStatement : Prop := GenInitB recordOf

/-- The lower recovery leaf of blend box `0` for `recordOf`. -/
@[expose] def BlendPrevTiltLowerStatement : Prop := GenRecoverBLower recordOf 0

/-- The lower recovery leaf of blend box `1` for `recordOf`. -/
@[expose] def BlendTopTiltLowerStatement : Prop := GenRecoverBLower recordOf 1

/-- The lower recovery leaf of blend box `2` for `recordOf`. -/
@[expose] def BlendTopRelTiltLowerStatement : Prop := GenRecoverBLower recordOf 2

/-- The lower recovery leaf of blend box `3` for `recordOf`. -/
@[expose] def BlendPrevVorticityLowerStatement : Prop := GenRecoverBLower recordOf 3

/-- The lower recovery leaf of blend box `4` for `recordOf`. -/
@[expose] def BlendTopLogLengthDriftLowerStatement : Prop := GenRecoverBLower recordOf 4

/-- The lower recovery leaf of blend box `5` for `recordOf`. -/
@[expose] def BlendPrevLogLengthDriftLowerStatement : Prop := GenRecoverBLower recordOf 5

/-- The lower recovery leaf of blend box `6` for `recordOf`. -/
@[expose] def BlendPrevGradientRatioLowerStatement : Prop := GenRecoverBLower recordOf 6

/-- The lower recovery leaf of blend box `7` for `recordOf`. -/
@[expose] def BlendTopAmplitudeLowerStatement : Prop := GenRecoverBLower recordOf 7

/-- The lower recovery leaf of blend box `8` for `recordOf`. -/
@[expose] def BlendTopSlopeRatioLowerStatement : Prop := GenRecoverBLower recordOf 8

/-- The lower recovery leaf of blend box `9` for `recordOf`. -/
@[expose] def BlendStirringAngleLowerStatement : Prop := GenRecoverBLower recordOf 9

/-- The upper recovery leaf of blend box `0` for `recordOf`. -/
@[expose] def BlendPrevTiltUpperStatement : Prop := GenRecoverBUpper recordOf 0

/-- The upper recovery leaf of blend box `1` for `recordOf`. -/
@[expose] def BlendTopTiltUpperStatement : Prop := GenRecoverBUpper recordOf 1

/-- The upper recovery leaf of blend box `2` for `recordOf`. -/
@[expose] def BlendTopRelTiltUpperStatement : Prop := GenRecoverBUpper recordOf 2

/-- The upper recovery leaf of blend box `3` for `recordOf`. -/
@[expose] def BlendPrevVorticityUpperStatement : Prop := GenRecoverBUpper recordOf 3

/-- The upper recovery leaf of blend box `4` for `recordOf`. -/
@[expose] def BlendTopLogLengthDriftUpperStatement : Prop := GenRecoverBUpper recordOf 4

/-- The upper recovery leaf of blend box `5` for `recordOf`. -/
@[expose] def BlendPrevLogLengthDriftUpperStatement : Prop := GenRecoverBUpper recordOf 5

/-- The upper recovery leaf of blend box `6` for `recordOf`. -/
@[expose] def BlendPrevGradientRatioUpperStatement : Prop := GenRecoverBUpper recordOf 6

/-- The upper recovery leaf of blend box `7` for `recordOf`. -/
@[expose] def BlendTopAmplitudeUpperStatement : Prop := GenRecoverBUpper recordOf 7

/-- The upper recovery leaf of blend box `8` for `recordOf`. -/
@[expose] def BlendTopSlopeRatioUpperStatement : Prop := GenRecoverBUpper recordOf 8

/-- The upper recovery leaf of blend box `9` for `recordOf`. -/
@[expose] def BlendStirringAngleUpperStatement : Prop := GenRecoverBUpper recordOf 9

/-- The generic leaf `GenRecoverBCompact` for `recordOf`. -/
@[expose] def BlendCompactStatement : Prop := GenRecoverBCompact recordOf

/-- The generic leaf `GenInitS` for `recordOf`. -/
@[expose] def SteerInitStatement : Prop := GenInitS recordOf

/-- The lower recovery leaf of steer box `0` for `recordOf`. -/
@[expose] def SteerPrevTiltLowerStatement : Prop := GenRecoverSLower recordOf 0

/-- The lower recovery leaf of steer box `1` for `recordOf`. -/
@[expose] def SteerTopTiltLowerStatement : Prop := GenRecoverSLower recordOf 1

/-- The lower recovery leaf of steer box `2` for `recordOf`. -/
@[expose] def SteerTopRelTiltLowerStatement : Prop := GenRecoverSLower recordOf 2

/-- The lower recovery leaf of steer box `3` for `recordOf`. -/
@[expose] def SteerPrevVorticityLowerStatement : Prop := GenRecoverSLower recordOf 3

/-- The lower recovery leaf of steer box `4` for `recordOf`. -/
@[expose] def SteerTopLengthLowerStatement : Prop := GenRecoverSLower recordOf 4

/-- The lower recovery leaf of steer box `5` for `recordOf`. -/
@[expose] def SteerPrevLogLengthDriftLowerStatement : Prop := GenRecoverSLower recordOf 5

/-- The lower recovery leaf of steer box `6` for `recordOf`. -/
@[expose] def SteerPrevGradientRatioLowerStatement : Prop := GenRecoverSLower recordOf 6

/-- The lower recovery leaf of steer box `7` for `recordOf`. -/
@[expose] def SteerTopLengthRatioLowerStatement : Prop := GenRecoverSLower recordOf 7

/-- The lower recovery leaf of steer box `8` for `recordOf`. -/
@[expose] def SteerPrevNormVorticityLowerStatement : Prop := GenRecoverSLower recordOf 8

/-- The lower recovery leaf of steer box `9` for `recordOf`. -/
@[expose] def SteerTopLengthRatioSharpLowerStatement : Prop := GenRecoverSLower recordOf 9

/-- The lower recovery leaf of steer box `10` for `recordOf`. -/
@[expose] def SteerPrevNormVorticitySharpLowerStatement : Prop := GenRecoverSLower recordOf 10

/-- The lower recovery leaf of steer box `11` for `recordOf`. -/
@[expose] def SteerTopAmplitudeLowerStatement : Prop := GenRecoverSLower recordOf 11

/-- The lower recovery leaf of steer box `12` for `recordOf`. -/
@[expose] def SteerStirringAngleLowerStatement : Prop := GenRecoverSLower recordOf 12

/-- The upper recovery leaf of steer box `0` for `recordOf`. -/
@[expose] def SteerPrevTiltUpperStatement : Prop := GenRecoverSUpper recordOf 0

/-- The upper recovery leaf of steer box `1` for `recordOf`. -/
@[expose] def SteerTopTiltUpperStatement : Prop := GenRecoverSUpper recordOf 1

/-- The upper recovery leaf of steer box `2` for `recordOf`. -/
@[expose] def SteerTopRelTiltUpperStatement : Prop := GenRecoverSUpper recordOf 2

/-- The upper recovery leaf of steer box `3` for `recordOf`. -/
@[expose] def SteerPrevVorticityUpperStatement : Prop := GenRecoverSUpper recordOf 3

/-- The upper recovery leaf of steer box `4` for `recordOf`. -/
@[expose] def SteerTopLengthUpperStatement : Prop := GenRecoverSUpper recordOf 4

/-- The upper recovery leaf of steer box `5` for `recordOf`. -/
@[expose] def SteerPrevLogLengthDriftUpperStatement : Prop := GenRecoverSUpper recordOf 5

/-- The upper recovery leaf of steer box `6` for `recordOf`. -/
@[expose] def SteerPrevGradientRatioUpperStatement : Prop := GenRecoverSUpper recordOf 6

/-- The upper recovery leaf of steer box `7` for `recordOf`. -/
@[expose] def SteerTopLengthRatioUpperStatement : Prop := GenRecoverSUpper recordOf 7

/-- The upper recovery leaf of steer box `8` for `recordOf`. -/
@[expose] def SteerPrevNormVorticityUpperStatement : Prop := GenRecoverSUpper recordOf 8

/-- The upper recovery leaf of steer box `9` for `recordOf`. -/
@[expose] def SteerTopLengthRatioSharpUpperStatement : Prop := GenRecoverSUpper recordOf 9

/-- The upper recovery leaf of steer box `10` for `recordOf`. -/
@[expose] def SteerPrevNormVorticitySharpUpperStatement : Prop := GenRecoverSUpper recordOf 10

/-- The upper recovery leaf of steer box `11` for `recordOf`. -/
@[expose] def SteerTopAmplitudeUpperStatement : Prop := GenRecoverSUpper recordOf 11

/-- The upper recovery leaf of steer box `12` for `recordOf`. -/
@[expose] def SteerStirringAngleUpperStatement : Prop := GenRecoverSUpper recordOf 12

/-- The generic leaf `GenRecoverSCompact` for `recordOf`. -/
@[expose] def SteerCompactStatement : Prop := GenRecoverSCompact recordOf

/-- The generic leaf `GenSignsZero` for `recordOf`. -/
@[expose] def LandingNegAtZeroStatement : Prop := GenSignsZero recordOf

/-- The generic leaf `GenSignsMax` for `recordOf`. -/
@[expose] def LandingNonnegAtMaxStatement : Prop := GenSignsMax recordOf

/-- The lower recoveries of the growth boxes of the older layers for `recordOf`. -/
@[expose] def GrowthOlderLayersLowerStatement : Prop := GenRecoverGLowerFrom recordOf 9

/-- The upper recoveries of the growth boxes of the older layers for `recordOf`. -/
@[expose] def GrowthOlderLayersUpperStatement : Prop := GenRecoverGUpperFrom recordOf 9

/-- The lower recoveries of the blend boxes of the older layers for `recordOf`. -/
@[expose] def BlendOlderLayersLowerStatement : Prop := GenRecoverBLowerFrom recordOf 10

/-- The upper recoveries of the blend boxes of the older layers for `recordOf`. -/
@[expose] def BlendOlderLayersUpperStatement : Prop := GenRecoverBUpperFrom recordOf 10

/-- The lower recoveries of the steer boxes of the older layers for `recordOf`. -/
@[expose] def SteerOlderLayersLowerStatement : Prop := GenRecoverSLowerFrom recordOf 13

/-- The upper recoveries of the steer boxes of the older layers for `recordOf`. -/
@[expose] def SteerOlderLayersUpperStatement : Prop := GenRecoverSUpperFrom recordOf 13

end Leaves
end AffineCore
