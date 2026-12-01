/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public import DeGregorio.Certificates.Residual.Convolution.WeightedSum
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public meta import DeGregorio.Certificates.Residual.Convolution.WeightedSum
public import CAS.CEGA

/-!
# The square integral of the third spline jet

The existing exact source table supplies this certificate without new sample data.
The square mass retains the small extent of the large third derivatives near
support, instead of charging their maximum on every cell.
-/

@[expose] public section

noncomputable section

open MeasureTheory DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product

/-- Exact squared integer mass of the cubic coefficients, including zero padding. -/
theorem source_square_mass :
    (Source.data 3).sumMap (fun _ v ↦ (v / 2) ^ 2) 0 =
      250607640581958111490741207853141327872000000000000 := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product
