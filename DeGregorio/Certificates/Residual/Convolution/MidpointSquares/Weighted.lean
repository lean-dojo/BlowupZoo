/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Table
public import DeGregorio.Certificates.Residual.Convolution.WeightedSum
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Table
public meta import DeGregorio.Certificates.Residual.Convolution.WeightedSum

/-!
# The left weighted sum of the canonical residual midpoint squares

The table of bounds for the squared canonical residual at the panel midpoints is summed once more,
now with the weight `xᵢ⁻⁴` on the left half of the mesh and zero on the right half.
`left_weighted_integer_sum` states that the sum of the entries of `data` times `leftMidpointWeight`,
each product rounded up, is the integer `749184555215448601919491`. It is one `cega [fast]` on the
stored integers, with no new enclosure of the residual.
`DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Midpoints` deduces a bound for
the left midpoint sum of the squared candidate residual divided by `x⁴`.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.Convolution.MidpointSquares

/-- Reweighting the existing integer table needs no new convolution checks. -/
theorem left_weighted_integer_sum :
    data.sumMap (weightedSquare leftMidpointWeight) 0 = 749184555215448601919491 := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.MidpointSquares
