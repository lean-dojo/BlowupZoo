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
`LemSGenRecoverGLowerFromRec`). The modules of `AffineCore/Proofs/Leaves` prove each of these
propositions `X` as `X.proof`.
-/

public section

namespace AffineCore
namespace Leaves

/-- The generic leaf `LemSGenFit` for `recordOf`. -/
@[expose] def LemSGenFitRec : Prop := LemSGenFit recordOf

/-- The generic leaf `LemSGenWfG` for `recordOf`. -/
@[expose] def LemSGenWfGRec : Prop := LemSGenWfG recordOf

/-- The generic leaf `LemSGenWfB` for `recordOf`. -/
@[expose] def LemSGenWfBRec : Prop := LemSGenWfB recordOf

/-- The generic leaf `LemSGenWfS` for `recordOf`. -/
@[expose] def LemSGenWfSRec : Prop := LemSGenWfS recordOf

/-- The generic leaf `LemSGenInitG` for `recordOf`. -/
@[expose] def LemSGenInitGRec : Prop := LemSGenInitG recordOf

/-- The lower recovery leaf of growth box `0` for `recordOf`. -/
@[expose] def GrowthPrevTiltLowerStatement : Prop := LemSGenRecoverGLower recordOf 0

/-- The lower recovery leaf of growth box `1` for `recordOf`. -/
@[expose] def GrowthTopTiltLowerStatement : Prop := LemSGenRecoverGLower recordOf 1

/-- The lower recovery leaf of growth box `2` for `recordOf`. -/
@[expose] def GrowthTopRelTiltLowerStatement : Prop := LemSGenRecoverGLower recordOf 2

/-- The lower recovery leaf of growth box `3` for `recordOf`. -/
@[expose] def GrowthPrevVorticityLowerStatement : Prop := LemSGenRecoverGLower recordOf 3

/-- The lower recovery leaf of growth box `4` for `recordOf`. -/
@[expose] def GrowthTopLengthLowerStatement : Prop := LemSGenRecoverGLower recordOf 4

/-- The lower recovery leaf of growth box `5` for `recordOf`. -/
@[expose] def GrowthPrevLogLengthDriftLowerStatement : Prop := LemSGenRecoverGLower recordOf 5

/-- The lower recovery leaf of growth box `6` for `recordOf`. -/
@[expose] def GrowthPrevGradientRatioLowerStatement : Prop := LemSGenRecoverGLower recordOf 6

/-- The lower recovery leaf of growth box `7` for `recordOf`. -/
@[expose] def GrowthTopSlopeRatioLowerStatement : Prop := LemSGenRecoverGLower recordOf 7

/-- The lower recovery leaf of growth box `8` for `recordOf`. -/
@[expose] def GrowthStirringAngleLowerStatement : Prop := LemSGenRecoverGLower recordOf 8

/-- The upper recovery leaf of growth box `0` for `recordOf`. -/
@[expose] def GrowthPrevTiltUpperStatement : Prop := LemSGenRecoverGUpper recordOf 0

/-- The upper recovery leaf of growth box `1` for `recordOf`. -/
@[expose] def GrowthTopTiltUpperStatement : Prop := LemSGenRecoverGUpper recordOf 1

/-- The upper recovery leaf of growth box `2` for `recordOf`. -/
@[expose] def GrowthTopRelTiltUpperStatement : Prop := LemSGenRecoverGUpper recordOf 2

/-- The upper recovery leaf of growth box `3` for `recordOf`. -/
@[expose] def GrowthPrevVorticityUpperStatement : Prop := LemSGenRecoverGUpper recordOf 3

/-- The upper recovery leaf of growth box `4` for `recordOf`. -/
@[expose] def GrowthTopLengthUpperStatement : Prop := LemSGenRecoverGUpper recordOf 4

/-- The upper recovery leaf of growth box `5` for `recordOf`. -/
@[expose] def GrowthPrevLogLengthDriftUpperStatement : Prop := LemSGenRecoverGUpper recordOf 5

/-- The upper recovery leaf of growth box `6` for `recordOf`. -/
@[expose] def GrowthPrevGradientRatioUpperStatement : Prop := LemSGenRecoverGUpper recordOf 6

/-- The upper recovery leaf of growth box `7` for `recordOf`. -/
@[expose] def GrowthTopSlopeRatioUpperStatement : Prop := LemSGenRecoverGUpper recordOf 7

/-- The upper recovery leaf of growth box `8` for `recordOf`. -/
@[expose] def GrowthStirringAngleUpperStatement : Prop := LemSGenRecoverGUpper recordOf 8

/-- The generic leaf `LemSGenRecoverGCompact` for `recordOf`. -/
@[expose] def LemSGenRecoverGCompactRec : Prop := LemSGenRecoverGCompact recordOf

/-- The generic leaf `LemSGenHits` for `recordOf`. -/
@[expose] def LemSGenHitsRec : Prop := LemSGenHits recordOf

/-- The generic leaf `LemSGenInitB` for `recordOf`. -/
@[expose] def LemSGenInitBRec : Prop := LemSGenInitB recordOf

/-- The lower recovery leaf of blend box `0` for `recordOf`. -/
@[expose] def BlendPrevTiltLowerStatement : Prop := LemSGenRecoverBLower recordOf 0

/-- The lower recovery leaf of blend box `1` for `recordOf`. -/
@[expose] def BlendTopTiltLowerStatement : Prop := LemSGenRecoverBLower recordOf 1

/-- The lower recovery leaf of blend box `2` for `recordOf`. -/
@[expose] def BlendTopRelTiltLowerStatement : Prop := LemSGenRecoverBLower recordOf 2

/-- The lower recovery leaf of blend box `3` for `recordOf`. -/
@[expose] def BlendPrevVorticityLowerStatement : Prop := LemSGenRecoverBLower recordOf 3

/-- The lower recovery leaf of blend box `4` for `recordOf`. -/
@[expose] def BlendTopLogLengthDriftLowerStatement : Prop := LemSGenRecoverBLower recordOf 4

/-- The lower recovery leaf of blend box `5` for `recordOf`. -/
@[expose] def BlendPrevLogLengthDriftLowerStatement : Prop := LemSGenRecoverBLower recordOf 5

/-- The lower recovery leaf of blend box `6` for `recordOf`. -/
@[expose] def BlendPrevGradientRatioLowerStatement : Prop := LemSGenRecoverBLower recordOf 6

/-- The lower recovery leaf of blend box `7` for `recordOf`. -/
@[expose] def BlendTopAmplitudeLowerStatement : Prop := LemSGenRecoverBLower recordOf 7

/-- The lower recovery leaf of blend box `8` for `recordOf`. -/
@[expose] def BlendTopSlopeRatioLowerStatement : Prop := LemSGenRecoverBLower recordOf 8

/-- The lower recovery leaf of blend box `9` for `recordOf`. -/
@[expose] def BlendStirringAngleLowerStatement : Prop := LemSGenRecoverBLower recordOf 9

/-- The upper recovery leaf of blend box `0` for `recordOf`. -/
@[expose] def BlendPrevTiltUpperStatement : Prop := LemSGenRecoverBUpper recordOf 0

/-- The upper recovery leaf of blend box `1` for `recordOf`. -/
@[expose] def BlendTopTiltUpperStatement : Prop := LemSGenRecoverBUpper recordOf 1

/-- The upper recovery leaf of blend box `2` for `recordOf`. -/
@[expose] def BlendTopRelTiltUpperStatement : Prop := LemSGenRecoverBUpper recordOf 2

/-- The upper recovery leaf of blend box `3` for `recordOf`. -/
@[expose] def BlendPrevVorticityUpperStatement : Prop := LemSGenRecoverBUpper recordOf 3

/-- The upper recovery leaf of blend box `4` for `recordOf`. -/
@[expose] def BlendTopLogLengthDriftUpperStatement : Prop := LemSGenRecoverBUpper recordOf 4

/-- The upper recovery leaf of blend box `5` for `recordOf`. -/
@[expose] def BlendPrevLogLengthDriftUpperStatement : Prop := LemSGenRecoverBUpper recordOf 5

/-- The upper recovery leaf of blend box `6` for `recordOf`. -/
@[expose] def BlendPrevGradientRatioUpperStatement : Prop := LemSGenRecoverBUpper recordOf 6

/-- The upper recovery leaf of blend box `7` for `recordOf`. -/
@[expose] def BlendTopAmplitudeUpperStatement : Prop := LemSGenRecoverBUpper recordOf 7

/-- The upper recovery leaf of blend box `8` for `recordOf`. -/
@[expose] def BlendTopSlopeRatioUpperStatement : Prop := LemSGenRecoverBUpper recordOf 8

/-- The upper recovery leaf of blend box `9` for `recordOf`. -/
@[expose] def BlendStirringAngleUpperStatement : Prop := LemSGenRecoverBUpper recordOf 9

/-- The generic leaf `LemSGenRecoverBCompact` for `recordOf`. -/
@[expose] def LemSGenRecoverBCompactRec : Prop := LemSGenRecoverBCompact recordOf

/-- The generic leaf `LemSGenInitS` for `recordOf`. -/
@[expose] def LemSGenInitSRec : Prop := LemSGenInitS recordOf

/-- The lower recovery leaf of steer box `0` for `recordOf`. -/
@[expose] def SteerPrevTiltLowerStatement : Prop := LemSGenRecoverSLower recordOf 0

/-- The lower recovery leaf of steer box `1` for `recordOf`. -/
@[expose] def SteerTopTiltLowerStatement : Prop := LemSGenRecoverSLower recordOf 1

/-- The lower recovery leaf of steer box `2` for `recordOf`. -/
@[expose] def SteerTopRelTiltLowerStatement : Prop := LemSGenRecoverSLower recordOf 2

/-- The lower recovery leaf of steer box `3` for `recordOf`. -/
@[expose] def SteerPrevVorticityLowerStatement : Prop := LemSGenRecoverSLower recordOf 3

/-- The lower recovery leaf of steer box `4` for `recordOf`. -/
@[expose] def SteerTopLengthLowerStatement : Prop := LemSGenRecoverSLower recordOf 4

/-- The lower recovery leaf of steer box `5` for `recordOf`. -/
@[expose] def SteerPrevLogLengthDriftLowerStatement : Prop := LemSGenRecoverSLower recordOf 5

/-- The lower recovery leaf of steer box `6` for `recordOf`. -/
@[expose] def SteerPrevGradientRatioLowerStatement : Prop := LemSGenRecoverSLower recordOf 6

/-- The lower recovery leaf of steer box `7` for `recordOf`. -/
@[expose] def SteerTopLengthRatioLowerStatement : Prop := LemSGenRecoverSLower recordOf 7

/-- The lower recovery leaf of steer box `8` for `recordOf`. -/
@[expose] def SteerPrevNormVorticityLowerStatement : Prop := LemSGenRecoverSLower recordOf 8

/-- The lower recovery leaf of steer box `9` for `recordOf`. -/
@[expose] def SteerTopLengthRatioSharpLowerStatement : Prop := LemSGenRecoverSLower recordOf 9

/-- The lower recovery leaf of steer box `10` for `recordOf`. -/
@[expose] def SteerPrevNormVorticitySharpLowerStatement : Prop := LemSGenRecoverSLower recordOf 10

/-- The lower recovery leaf of steer box `11` for `recordOf`. -/
@[expose] def SteerTopAmplitudeLowerStatement : Prop := LemSGenRecoverSLower recordOf 11

/-- The lower recovery leaf of steer box `12` for `recordOf`. -/
@[expose] def SteerStirringAngleLowerStatement : Prop := LemSGenRecoverSLower recordOf 12

/-- The upper recovery leaf of steer box `0` for `recordOf`. -/
@[expose] def SteerPrevTiltUpperStatement : Prop := LemSGenRecoverSUpper recordOf 0

/-- The upper recovery leaf of steer box `1` for `recordOf`. -/
@[expose] def SteerTopTiltUpperStatement : Prop := LemSGenRecoverSUpper recordOf 1

/-- The upper recovery leaf of steer box `2` for `recordOf`. -/
@[expose] def SteerTopRelTiltUpperStatement : Prop := LemSGenRecoverSUpper recordOf 2

/-- The upper recovery leaf of steer box `3` for `recordOf`. -/
@[expose] def SteerPrevVorticityUpperStatement : Prop := LemSGenRecoverSUpper recordOf 3

/-- The upper recovery leaf of steer box `4` for `recordOf`. -/
@[expose] def SteerTopLengthUpperStatement : Prop := LemSGenRecoverSUpper recordOf 4

/-- The upper recovery leaf of steer box `5` for `recordOf`. -/
@[expose] def SteerPrevLogLengthDriftUpperStatement : Prop := LemSGenRecoverSUpper recordOf 5

/-- The upper recovery leaf of steer box `6` for `recordOf`. -/
@[expose] def SteerPrevGradientRatioUpperStatement : Prop := LemSGenRecoverSUpper recordOf 6

/-- The upper recovery leaf of steer box `7` for `recordOf`. -/
@[expose] def SteerTopLengthRatioUpperStatement : Prop := LemSGenRecoverSUpper recordOf 7

/-- The upper recovery leaf of steer box `8` for `recordOf`. -/
@[expose] def SteerPrevNormVorticityUpperStatement : Prop := LemSGenRecoverSUpper recordOf 8

/-- The upper recovery leaf of steer box `9` for `recordOf`. -/
@[expose] def SteerTopLengthRatioSharpUpperStatement : Prop := LemSGenRecoverSUpper recordOf 9

/-- The upper recovery leaf of steer box `10` for `recordOf`. -/
@[expose] def SteerPrevNormVorticitySharpUpperStatement : Prop := LemSGenRecoverSUpper recordOf 10

/-- The upper recovery leaf of steer box `11` for `recordOf`. -/
@[expose] def SteerTopAmplitudeUpperStatement : Prop := LemSGenRecoverSUpper recordOf 11

/-- The upper recovery leaf of steer box `12` for `recordOf`. -/
@[expose] def SteerStirringAngleUpperStatement : Prop := LemSGenRecoverSUpper recordOf 12

/-- The generic leaf `LemSGenRecoverSCompact` for `recordOf`. -/
@[expose] def LemSGenRecoverSCompactRec : Prop := LemSGenRecoverSCompact recordOf

/-- The generic leaf `LemSGenSignsZero` for `recordOf`. -/
@[expose] def LemSGenSignsZeroRec : Prop := LemSGenSignsZero recordOf

/-- The generic leaf `LemSGenSignsMax` for `recordOf`. -/
@[expose] def LemSGenSignsMaxRec : Prop := LemSGenSignsMax recordOf

/-- The lower recoveries of the growth boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverGLowerFromRec : Prop := LemSGenRecoverGLowerFrom recordOf 9

/-- The upper recoveries of the growth boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverGUpperFromRec : Prop := LemSGenRecoverGUpperFrom recordOf 9

/-- The lower recoveries of the blend boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverBLowerFromRec : Prop := LemSGenRecoverBLowerFrom recordOf 10

/-- The upper recoveries of the blend boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverBUpperFromRec : Prop := LemSGenRecoverBUpperFrom recordOf 10

/-- The lower recoveries of the steer boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverSLowerFromRec : Prop := LemSGenRecoverSLowerFrom recordOf 13

/-- The upper recoveries of the steer boxes of the older layers for `recordOf`. -/
@[expose] def LemSGenRecoverSUpperFromRec : Prop := LemSGenRecoverSUpperFrom recordOf 13

end Leaves
end AffineCore
