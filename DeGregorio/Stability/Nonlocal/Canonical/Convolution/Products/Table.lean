/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableSoundness
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public import CAS.Numerics.Tactic
public import CAS.Numerics.SignedPolynomial
public import CAS.Numerics.ZigzagBlocks
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Source.Table
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Kernel.Table
public meta import CAS.Numerics.Json
public meta import CAS.Numerics.ZigzagBlocks

/-!
# Signed polynomial coefficients

The JSON columns are proposals. The balanced representation and finite replay
use the shared certificate interface; no separate source blocks are needed.
Each product is checked on the slot blocks of its three tables: the zigzag codes are spread to
slots of 256 bits and split into packed positive and negative parts, and four natural
multiplications replace the signed packed product (`signedProductCheck_of_zigzag`).

`Computation/generate_products.py` proposes `candidates.json` by integer multiplication of the
packed source and kernel coefficients, one column per degree pair.
-/

@[expose] public section

open CAS.Numerics DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products

/-- The candidate column `pair00`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair00Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair00" 32768

/-- The candidate column `pair11`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair11Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair11" 32768

/-- The candidate column `pair22`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair22Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair22" 32768

/-- The candidate column `pair33`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair33Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair33" 32768

/-- The candidate column `pair10`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair10Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair10" 32768

/-- The candidate column `pair21`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair21Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair21" 32768

/-- The candidate column `pair32`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair32Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair32" 32768

/-- The candidate column `pair20`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair20Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair20" 32768

/-- The candidate column `pair31`, in blocks of 128 signed (zigzag) slots of 192 bits. -/
def pair31Blocks : ℕ → ℕ :=
  json_slot_blocks% zigzag 192 128 (include_str "candidates.json") "pair31" 32768

/-- Cache all balanced columns once for repeated row and packing checks. -/
@[irreducible] def dataTrees : Array (CoefficientTree 15) :=
  #[.ofFnBlock (blockSlot 192 128 pair00Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair11Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair22Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair33Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair10Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair21Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair32Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair20Blocks) 15 0,
    .ofFnBlock (blockSlot 192 128 pair31Blocks) 15 0]

/-- Balanced coefficients, including the checked zero padding. -/
def data (r : Fin 9) : CoefficientTree 15 :=
  dataTrees[r.val]?.getD (.ofArrayBlock #[] 15 0)

/-- Source monomial degrees of the products used by the profile's first two jets. -/
def sourceDegree (k : Fin 9) : Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 2, 3] k

/-- Moment degrees paired with the source monomials. -/
def kernelDegree (k : Fin 9) : Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 0, 1] k

/-- The column `pair00` of `data`, read from its slot blocks. -/
theorem data_zero : data 0 = .ofFnBlock (blockSlot 192 128 pair00Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair11` of `data`, read from its slot blocks. -/
theorem data_one : data 1 = .ofFnBlock (blockSlot 192 128 pair11Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair22` of `data`, read from its slot blocks. -/
theorem data_two : data 2 = .ofFnBlock (blockSlot 192 128 pair22Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair33` of `data`, read from its slot blocks. -/
theorem data_three : data 3 = .ofFnBlock (blockSlot 192 128 pair33Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair10` of `data`, read from its slot blocks. -/
theorem data_four : data 4 = .ofFnBlock (blockSlot 192 128 pair10Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair21` of `data`, read from its slot blocks. -/
theorem data_five : data 5 = .ofFnBlock (blockSlot 192 128 pair21Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair32` of `data`, read from its slot blocks. -/
theorem data_six : data 6 = .ofFnBlock (blockSlot 192 128 pair32Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair20` of `data`, read from its slot blocks. -/
theorem data_seven : data 7 = .ofFnBlock (blockSlot 192 128 pair20Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

/-- The column `pair31` of `data`, read from its slot blocks. -/
theorem data_eight : data 8 = .ofFnBlock (blockSlot 192 128 pair31Blocks) 15 0 := by
  unfold data
  rw [dataTrees]
  rfl

private theorem product_0 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree0Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree0Blocks 8 0)
    (spreadBlocks 192 256 7 pair00Blocks 8 0) = true := by
  cega [fast]

private theorem checked_0 :
    signedProductCheck 256 (Source.data 0) (Kernel.data 0) (data 0) = true := by
  rw [Source.data_zero, Kernel.data_zero, data_zero]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_0

private theorem product_1 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree1Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree1Blocks 8 0)
    (spreadBlocks 192 256 7 pair11Blocks 8 0) = true := by
  cega [fast]

private theorem checked_1 :
    signedProductCheck 256 (Source.data 1) (Kernel.data 1) (data 1) = true := by
  rw [Source.data_one, Kernel.data_one, data_one]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_1

private theorem product_2 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree2Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree2Blocks 8 0)
    (spreadBlocks 192 256 7 pair22Blocks 8 0) = true := by
  cega [fast]

private theorem checked_2 :
    signedProductCheck 256 (Source.data 2) (Kernel.data 2) (data 2) = true := by
  rw [Source.data_two, Kernel.data_two, data_two]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_2

private theorem product_3 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree3Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree3Blocks 8 0)
    (spreadBlocks 192 256 7 pair33Blocks 8 0) = true := by
  cega [fast]

private theorem checked_3 :
    signedProductCheck 256 (Source.data 3) (Kernel.data 3) (data 3) = true := by
  rw [Source.data_three, Kernel.data_three, data_three]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_3

private theorem product_4 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree1Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree0Blocks 8 0)
    (spreadBlocks 192 256 7 pair10Blocks 8 0) = true := by
  cega [fast]

private theorem checked_4 :
    signedProductCheck 256 (Source.data 1) (Kernel.data 0) (data 4) = true := by
  rw [Source.data_one, Kernel.data_zero, data_four]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_4

private theorem product_5 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree2Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree1Blocks 8 0)
    (spreadBlocks 192 256 7 pair21Blocks 8 0) = true := by
  cega [fast]

private theorem checked_5 :
    signedProductCheck 256 (Source.data 2) (Kernel.data 1) (data 5) = true := by
  rw [Source.data_two, Kernel.data_one, data_five]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_5

private theorem product_6 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree3Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree2Blocks 8 0)
    (spreadBlocks 192 256 7 pair32Blocks 8 0) = true := by
  cega [fast]

private theorem checked_6 :
    signedProductCheck 256 (Source.data 3) (Kernel.data 2) (data 6) = true := by
  rw [Source.data_three, Kernel.data_two, data_six]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_6

private theorem product_7 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree2Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree0Blocks 8 0)
    (spreadBlocks 192 256 7 pair20Blocks 8 0) = true := by
  cega [fast]

private theorem checked_7 :
    signedProductCheck 256 (Source.data 2) (Kernel.data 0) (data 7) = true := by
  rw [Source.data_two, Kernel.data_zero, data_seven]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_7

private theorem product_8 : zigzagProductCheck 256 8192 32768 32768
    (spreadBlocks 88 256 7 Source.degree3Blocks 6 0)
    (spreadBlocks 96 256 7 Kernel.degree1Blocks 8 0)
    (spreadBlocks 192 256 7 pair31Blocks 8 0) = true := by
  cega [fast]

private theorem checked_8 :
    signedProductCheck 256 (Source.data 3) (Kernel.data 1) (data 8) = true := by
  rw [Source.data_three, Kernel.data_one, data_eight]
  exact signedProductCheck_of_zigzag (l := 7) (Da := 6) (Db := 8) (Dc := 8) rfl rfl rfl rfl
    (by norm_num) product_8

/-- A digit-mass bound and one exact multiplication certify each complete product. -/
theorem checked : ∀ k : Fin 9,
    signedProductCheck 256 (Source.data (sourceDegree k))
      (Kernel.data (kernelDegree k)) (data k) = true := by
  intro k
  fin_cases k
  exacts [checked_0, checked_1, checked_2, checked_3, checked_4, checked_5, checked_6,
    checked_7, checked_8]

/-- Packed integer replay proves every coefficient of the polynomial product. -/
private theorem polynomial_mul_eq (k : Fin 9) :
    signedPolynomial (Source.data (sourceDegree k)) *
      signedPolynomial (Kernel.data (kernelDegree k)) = signedPolynomial (data k) :=
  signedProductCheck_sound 256 _ _ _ (checked k)

/-- The checked integer product recovers the rational convolution on the common grid. -/
theorem rational_mul_eq (k : Fin 9) :
    Polynomial.ofFn 8000
        (fun i ↦ candidateCenteredCoefficients 0 i (sourceDegree k)) *
      Polynomial.ofFn 24000 (MomentTable.kernel (kernelDegree k)) =
        rationalPolynomial (sourceDenominator * kernelDenominator) (data k) := by
  rw [← rationalPolynomial_source_eq (sourceDegree k) (Source.data (sourceDegree k))
    (Source.data_checked (sourceDegree k)),
    ← rationalPolynomial_kernel_eq (kernelDegree k) (Kernel.data (kernelDegree k))
      (Kernel.data_checked (kernelDegree k))]
  exact rationalPolynomial_mul_eq _ _ _ _ _ (polynomial_mul_eq k)

end DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products
