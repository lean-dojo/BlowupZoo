/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableSoundness
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Mass
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableSoundness
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public meta import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Mass


/-!
# One checked multiplication for all third-jet target midpoints

The coefficient masses and the complete packed multiplication are checked
from the exact tables. The multiplication is replayed on the slot blocks of the three tables:
their zigzag codes are spread to slots of 256 bits and split into packed positive and negative
parts, and four natural multiplications give the signed packed product
(`packSignedBinary_mul_of_zigzag`).
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product

open DeGregorio.Certificates.Residual
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.MomentTable (kernel)

/-- The input and output masses fit within one packing digit. -/
private theorem mass_lt :
    signedMass (Source.data 3) * signedMass (Kernel.data 0) +
      signedMass data < (2 : ℤ) ^ 256 := by
  rw [source_mass, kernel_mass, product_mass]
  norm_num

private theorem product_checked : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree3Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree0Blocks 8 0)
    (spreadBlocks 184 256 7 dataBlocks 8 0) = true := by
  cega [fast]

/-- The natural replay checks the complete signed integer multiplication. -/
private theorem packed_eq :
    packSignedBinary 256 (Source.data 3) *
      packSignedBinary 256 (Kernel.data 0) =
        packSignedBinary 256 data := by
  rw [Source.data_three, Kernel.data_zero, data]
  exact packSignedBinary_mul_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) product_checked

/-- Every signed product coefficient is certified simultaneously. -/
private theorem polynomial_mul_eq :
    signedPolynomial (Source.data 3) * signedPolynomial (Kernel.data 0) =
      signedPolynomial data :=
  signedPolynomial_mul_eq_of_packed _ _ _ mass_lt packed_eq

/-- The product uses the exact frozen cubic column and the checked log moments. -/
theorem rational_mul_eq :
    Polynomial.ofFn 8000
        (fun i ↦ candidateCenteredCoefficients 0 i 3) *
      Polynomial.ofFn 24000 (kernel 0) =
        rationalPolynomial (sourceDenominator * kernelDenominator) data := by
  rw [← rationalPolynomial_source_eq 3 (Source.data 3)
    (Source.data_checked 3),
    ← rationalPolynomial_kernel_eq 0 (Kernel.data 0) (Kernel.data_checked 0)]
  exact rationalPolynomial_mul_eq _ _ _ _ _ polynomial_mul_eq

end DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product
