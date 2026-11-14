/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Table
public import DeGregorio.Certificates.Residual.Convolution.WeightedSum
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Table
public meta import DeGregorio.Certificates.Residual.Convolution.WeightedSum

/-! # The left weighted sum of the canonical residual midpoint squares -/

@[expose] public section

namespace DeGregorio.Certificates.Residual.Convolution.MidpointSquares

/-- Reweighting the existing integer table needs no new convolution checks. -/
theorem left_weighted_integer_sum :
    data.sumMap (weightedSquare leftMidpointWeight) 0 = 749184555215448601919491 := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.MidpointSquares
