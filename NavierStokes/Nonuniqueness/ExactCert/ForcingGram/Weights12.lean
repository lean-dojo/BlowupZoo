/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public meta import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms
import CAS.Numerics.Tactic

/-!
# The weights of the rows `384` to `415` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `384` to `415`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0384` to `forcingWeightA0415`, `forcingWeightB0384` to
  `forcingWeightB0415`: the stored numerators.
* `forcingWeight_check0384` to `forcingWeight_check0415`: the rows pass the test.
* `forcingWeightAs12`, `forcingWeightBs12`, `forcingWeights_check12`: the same as lists and
  one statement for the module.

## Relations

`orbitWeightCheck`, `orbitWeightA`, `orbitWeightB` are those of
`Exact/Transport/OrbitWeightPrograms.lean`; what a passed test proves is
`orbitWeights_le_of_check` (`Exact/Transport/OrbitWeights.lean`). `WeightSums.lean` collects the
38 modules.

## What stays open

Nothing here. Written by `Computation/Exact/generate-forcing-weights.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Transport

/-- The numerator over `2⁸⁰` of the weight `a` of the row `384`. Computed during
elaboration. -/
def forcingWeightA0384 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 384)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `384`. Computed during
elaboration. -/
def forcingWeightB0384 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 384)

/-- The stored weights of the row `384` pass the kernel test. -/
theorem forcingWeight_check0384 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 384 forcingWeightA0384
      forcingWeightB0384 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `385`. Computed during
elaboration. -/
def forcingWeightA0385 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 385)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `385`. Computed during
elaboration. -/
def forcingWeightB0385 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 385)

/-- The stored weights of the row `385` pass the kernel test. -/
theorem forcingWeight_check0385 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 385 forcingWeightA0385
      forcingWeightB0385 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `386`. Computed during
elaboration. -/
def forcingWeightA0386 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 386)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `386`. Computed during
elaboration. -/
def forcingWeightB0386 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 386)

/-- The stored weights of the row `386` pass the kernel test. -/
theorem forcingWeight_check0386 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 386 forcingWeightA0386
      forcingWeightB0386 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `387`. Computed during
elaboration. -/
def forcingWeightA0387 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 387)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `387`. Computed during
elaboration. -/
def forcingWeightB0387 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 387)

/-- The stored weights of the row `387` pass the kernel test. -/
theorem forcingWeight_check0387 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 387 forcingWeightA0387
      forcingWeightB0387 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `388`. Computed during
elaboration. -/
def forcingWeightA0388 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 388)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `388`. Computed during
elaboration. -/
def forcingWeightB0388 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 388)

/-- The stored weights of the row `388` pass the kernel test. -/
theorem forcingWeight_check0388 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 388 forcingWeightA0388
      forcingWeightB0388 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `389`. Computed during
elaboration. -/
def forcingWeightA0389 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 389)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `389`. Computed during
elaboration. -/
def forcingWeightB0389 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 389)

/-- The stored weights of the row `389` pass the kernel test. -/
theorem forcingWeight_check0389 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 389 forcingWeightA0389
      forcingWeightB0389 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `390`. Computed during
elaboration. -/
def forcingWeightA0390 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 390)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `390`. Computed during
elaboration. -/
def forcingWeightB0390 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 390)

/-- The stored weights of the row `390` pass the kernel test. -/
theorem forcingWeight_check0390 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 390 forcingWeightA0390
      forcingWeightB0390 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `391`. Computed during
elaboration. -/
def forcingWeightA0391 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 391)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `391`. Computed during
elaboration. -/
def forcingWeightB0391 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 391)

/-- The stored weights of the row `391` pass the kernel test. -/
theorem forcingWeight_check0391 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 391 forcingWeightA0391
      forcingWeightB0391 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `392`. Computed during
elaboration. -/
def forcingWeightA0392 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 392)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `392`. Computed during
elaboration. -/
def forcingWeightB0392 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 392)

/-- The stored weights of the row `392` pass the kernel test. -/
theorem forcingWeight_check0392 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 392 forcingWeightA0392
      forcingWeightB0392 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `393`. Computed during
elaboration. -/
def forcingWeightA0393 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 393)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `393`. Computed during
elaboration. -/
def forcingWeightB0393 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 393)

/-- The stored weights of the row `393` pass the kernel test. -/
theorem forcingWeight_check0393 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 393 forcingWeightA0393
      forcingWeightB0393 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `394`. Computed during
elaboration. -/
def forcingWeightA0394 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 394)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `394`. Computed during
elaboration. -/
def forcingWeightB0394 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 394)

/-- The stored weights of the row `394` pass the kernel test. -/
theorem forcingWeight_check0394 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 394 forcingWeightA0394
      forcingWeightB0394 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `395`. Computed during
elaboration. -/
def forcingWeightA0395 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 395)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `395`. Computed during
elaboration. -/
def forcingWeightB0395 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 395)

/-- The stored weights of the row `395` pass the kernel test. -/
theorem forcingWeight_check0395 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 395 forcingWeightA0395
      forcingWeightB0395 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `396`. Computed during
elaboration. -/
def forcingWeightA0396 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 396)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `396`. Computed during
elaboration. -/
def forcingWeightB0396 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 396)

/-- The stored weights of the row `396` pass the kernel test. -/
theorem forcingWeight_check0396 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 396 forcingWeightA0396
      forcingWeightB0396 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `397`. Computed during
elaboration. -/
def forcingWeightA0397 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 397)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `397`. Computed during
elaboration. -/
def forcingWeightB0397 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 397)

/-- The stored weights of the row `397` pass the kernel test. -/
theorem forcingWeight_check0397 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 397 forcingWeightA0397
      forcingWeightB0397 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `398`. Computed during
elaboration. -/
def forcingWeightA0398 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 398)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `398`. Computed during
elaboration. -/
def forcingWeightB0398 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 398)

/-- The stored weights of the row `398` pass the kernel test. -/
theorem forcingWeight_check0398 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 398 forcingWeightA0398
      forcingWeightB0398 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `399`. Computed during
elaboration. -/
def forcingWeightA0399 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 399)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `399`. Computed during
elaboration. -/
def forcingWeightB0399 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 399)

/-- The stored weights of the row `399` pass the kernel test. -/
theorem forcingWeight_check0399 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 399 forcingWeightA0399
      forcingWeightB0399 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `400`. Computed during
elaboration. -/
def forcingWeightA0400 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 400)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `400`. Computed during
elaboration. -/
def forcingWeightB0400 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 400)

/-- The stored weights of the row `400` pass the kernel test. -/
theorem forcingWeight_check0400 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 400 forcingWeightA0400
      forcingWeightB0400 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `401`. Computed during
elaboration. -/
def forcingWeightA0401 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 401)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `401`. Computed during
elaboration. -/
def forcingWeightB0401 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 401)

/-- The stored weights of the row `401` pass the kernel test. -/
theorem forcingWeight_check0401 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 401 forcingWeightA0401
      forcingWeightB0401 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `402`. Computed during
elaboration. -/
def forcingWeightA0402 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 402)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `402`. Computed during
elaboration. -/
def forcingWeightB0402 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 402)

/-- The stored weights of the row `402` pass the kernel test. -/
theorem forcingWeight_check0402 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 402 forcingWeightA0402
      forcingWeightB0402 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `403`. Computed during
elaboration. -/
def forcingWeightA0403 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 403)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `403`. Computed during
elaboration. -/
def forcingWeightB0403 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 403)

/-- The stored weights of the row `403` pass the kernel test. -/
theorem forcingWeight_check0403 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 403 forcingWeightA0403
      forcingWeightB0403 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `404`. Computed during
elaboration. -/
def forcingWeightA0404 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 404)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `404`. Computed during
elaboration. -/
def forcingWeightB0404 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 404)

/-- The stored weights of the row `404` pass the kernel test. -/
theorem forcingWeight_check0404 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 404 forcingWeightA0404
      forcingWeightB0404 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `405`. Computed during
elaboration. -/
def forcingWeightA0405 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 405)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `405`. Computed during
elaboration. -/
def forcingWeightB0405 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 405)

/-- The stored weights of the row `405` pass the kernel test. -/
theorem forcingWeight_check0405 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 405 forcingWeightA0405
      forcingWeightB0405 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `406`. Computed during
elaboration. -/
def forcingWeightA0406 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 406)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `406`. Computed during
elaboration. -/
def forcingWeightB0406 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 406)

/-- The stored weights of the row `406` pass the kernel test. -/
theorem forcingWeight_check0406 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 406 forcingWeightA0406
      forcingWeightB0406 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `407`. Computed during
elaboration. -/
def forcingWeightA0407 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 407)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `407`. Computed during
elaboration. -/
def forcingWeightB0407 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 407)

/-- The stored weights of the row `407` pass the kernel test. -/
theorem forcingWeight_check0407 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 407 forcingWeightA0407
      forcingWeightB0407 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `408`. Computed during
elaboration. -/
def forcingWeightA0408 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 408)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `408`. Computed during
elaboration. -/
def forcingWeightB0408 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 408)

/-- The stored weights of the row `408` pass the kernel test. -/
theorem forcingWeight_check0408 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 408 forcingWeightA0408
      forcingWeightB0408 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `409`. Computed during
elaboration. -/
def forcingWeightA0409 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 409)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `409`. Computed during
elaboration. -/
def forcingWeightB0409 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 409)

/-- The stored weights of the row `409` pass the kernel test. -/
theorem forcingWeight_check0409 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 409 forcingWeightA0409
      forcingWeightB0409 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `410`. Computed during
elaboration. -/
def forcingWeightA0410 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 410)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `410`. Computed during
elaboration. -/
def forcingWeightB0410 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 410)

/-- The stored weights of the row `410` pass the kernel test. -/
theorem forcingWeight_check0410 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 410 forcingWeightA0410
      forcingWeightB0410 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `411`. Computed during
elaboration. -/
def forcingWeightA0411 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 411)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `411`. Computed during
elaboration. -/
def forcingWeightB0411 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 411)

/-- The stored weights of the row `411` pass the kernel test. -/
theorem forcingWeight_check0411 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 411 forcingWeightA0411
      forcingWeightB0411 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `412`. Computed during
elaboration. -/
def forcingWeightA0412 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 412)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `412`. Computed during
elaboration. -/
def forcingWeightB0412 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 412)

/-- The stored weights of the row `412` pass the kernel test. -/
theorem forcingWeight_check0412 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 412 forcingWeightA0412
      forcingWeightB0412 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `413`. Computed during
elaboration. -/
def forcingWeightA0413 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 413)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `413`. Computed during
elaboration. -/
def forcingWeightB0413 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 413)

/-- The stored weights of the row `413` pass the kernel test. -/
theorem forcingWeight_check0413 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 413 forcingWeightA0413
      forcingWeightB0413 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `414`. Computed during
elaboration. -/
def forcingWeightA0414 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 414)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `414`. Computed during
elaboration. -/
def forcingWeightB0414 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 414)

/-- The stored weights of the row `414` pass the kernel test. -/
theorem forcingWeight_check0414 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 414 forcingWeightA0414
      forcingWeightB0414 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `415`. Computed during
elaboration. -/
def forcingWeightA0415 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 415)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `415`. Computed during
elaboration. -/
def forcingWeightB0415 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 415)

/-- The stored weights of the row `415` pass the kernel test. -/
theorem forcingWeight_check0415 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 415 forcingWeightA0415
      forcingWeightB0415 = true := by
  cega

/-- The stored numerators `a` of the rows `384` to `415`. -/
def forcingWeightAs12 : List ℕ := [
  forcingWeightA0384, forcingWeightA0385, forcingWeightA0386, forcingWeightA0387,
  forcingWeightA0388, forcingWeightA0389, forcingWeightA0390, forcingWeightA0391,
  forcingWeightA0392, forcingWeightA0393, forcingWeightA0394, forcingWeightA0395,
  forcingWeightA0396, forcingWeightA0397, forcingWeightA0398, forcingWeightA0399,
  forcingWeightA0400, forcingWeightA0401, forcingWeightA0402, forcingWeightA0403,
  forcingWeightA0404, forcingWeightA0405, forcingWeightA0406, forcingWeightA0407,
  forcingWeightA0408, forcingWeightA0409, forcingWeightA0410, forcingWeightA0411,
  forcingWeightA0412, forcingWeightA0413, forcingWeightA0414, forcingWeightA0415]

/-- The stored numerators `b` of the rows `384` to `415`. -/
def forcingWeightBs12 : List ℕ := [
  forcingWeightB0384, forcingWeightB0385, forcingWeightB0386, forcingWeightB0387,
  forcingWeightB0388, forcingWeightB0389, forcingWeightB0390, forcingWeightB0391,
  forcingWeightB0392, forcingWeightB0393, forcingWeightB0394, forcingWeightB0395,
  forcingWeightB0396, forcingWeightB0397, forcingWeightB0398, forcingWeightB0399,
  forcingWeightB0400, forcingWeightB0401, forcingWeightB0402, forcingWeightB0403,
  forcingWeightB0404, forcingWeightB0405, forcingWeightB0406, forcingWeightB0407,
  forcingWeightB0408, forcingWeightB0409, forcingWeightB0410, forcingWeightB0411,
  forcingWeightB0412, forcingWeightB0413, forcingWeightB0414, forcingWeightB0415]

/-- The rows `384` to `415` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check12 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (384 + r)
      (forcingWeightAs12.getD r 0) (forcingWeightBs12.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0384
  · exact forcingWeight_check0385
  · exact forcingWeight_check0386
  · exact forcingWeight_check0387
  · exact forcingWeight_check0388
  · exact forcingWeight_check0389
  · exact forcingWeight_check0390
  · exact forcingWeight_check0391
  · exact forcingWeight_check0392
  · exact forcingWeight_check0393
  · exact forcingWeight_check0394
  · exact forcingWeight_check0395
  · exact forcingWeight_check0396
  · exact forcingWeight_check0397
  · exact forcingWeight_check0398
  · exact forcingWeight_check0399
  · exact forcingWeight_check0400
  · exact forcingWeight_check0401
  · exact forcingWeight_check0402
  · exact forcingWeight_check0403
  · exact forcingWeight_check0404
  · exact forcingWeight_check0405
  · exact forcingWeight_check0406
  · exact forcingWeight_check0407
  · exact forcingWeight_check0408
  · exact forcingWeight_check0409
  · exact forcingWeight_check0410
  · exact forcingWeight_check0411
  · exact forcingWeight_check0412
  · exact forcingWeight_check0413
  · exact forcingWeight_check0414
  · exact forcingWeight_check0415

end NavierStokes.Nonuniqueness.Exact.November
