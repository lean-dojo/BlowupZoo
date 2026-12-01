/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Table
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public import CAS.CEGA
public import CAS.Numerics.ZigzagBlocks
public meta import CAS.Numerics.ZigzagBlocks
public meta import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Table
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table

/-!
# Exact coefficient masses for the third-jet convolution

Each mass is one remainder modulo `2 ^ 256 - 1` of the packed magnitudes of the table's zigzag
codes, computed from its slot blocks (`signedMass_ofBlocks`).
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product

open DeGregorio.Stability.Nonlocal.Canonical.Convolution

private theorem source_magnitudes :
    zigzagMagnitudes 256 (2 ^ (7 + 6)) (spreadBlocks 88 256 7 Source.degree3Blocks 6 0) %
      (2 ^ 256 - 1) = 102454132637621329920000000 := by
  cega [fast]

private theorem kernel_magnitudes :
    zigzagMagnitudes 256 (2 ^ (7 + 8)) (spreadBlocks 96 256 7 Kernel.degree0Blocks 8 0) %
      (2 ^ 256 - 1) = 4511256519954003407632110555463 := by
  cega [fast]

private theorem product_magnitudes :
    zigzagMagnitudes 256 (2 ^ (7 + 8)) (spreadBlocks 184 256 7 dataBlocks 8 0) %
      (2 ^ 256 - 1) =
      125438292053427631098676272847260483769920651116544000000 := by
  cega [fast]

/-- Exact absolute coefficient mass of the cubic source table. -/
theorem source_mass :
    signedMass (Source.data 3) = 102454132637621329920000000 := by
  rw [Source.data_three, signedMass_ofBlocks (q := 128) (depth := 13) (l := 7) (D := 6) (W := 256)
    rfl rfl (by norm_num), source_magnitudes]
  rfl

/-- Exact absolute coefficient mass of the logarithmic kernel table. -/
theorem kernel_mass :
    signedMass (Kernel.data 0) = 4511256519954003407632110555463 := by
  rw [Kernel.data_zero, signedMass_ofBlocks (q := 128) (depth := 15) (l := 7) (D := 8) (W := 256)
    rfl rfl (by norm_num), kernel_magnitudes]
  rfl

/-- Exact absolute coefficient mass of the convolution product table. -/
theorem product_mass :
    signedMass data = 125438292053427631098676272847260483769920651116544000000 := by
  rw [data, signedMass_ofBlocks (q := 128) (depth := 15) (l := 7) (D := 8) (W := 256)
    rfl rfl (by norm_num), product_magnitudes]
  rfl

end DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product
