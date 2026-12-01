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
# The weights of the rows `416` to `447` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `416` to `447`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0416` to `forcingWeightA0447`, `forcingWeightB0416` to
  `forcingWeightB0447`: the stored numerators.
* `forcingWeight_check0416` to `forcingWeight_check0447`: the rows pass the test.
* `forcingWeightAs13`, `forcingWeightBs13`, `forcingWeights_check13`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `416`. Computed during
elaboration. -/
def forcingWeightA0416 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 416)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `416`. Computed during
elaboration. -/
def forcingWeightB0416 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 416)

/-- The stored weights of the row `416` pass the kernel test. -/
theorem forcingWeight_check0416 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 416 forcingWeightA0416
      forcingWeightB0416 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `417`. Computed during
elaboration. -/
def forcingWeightA0417 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 417)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `417`. Computed during
elaboration. -/
def forcingWeightB0417 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 417)

/-- The stored weights of the row `417` pass the kernel test. -/
theorem forcingWeight_check0417 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 417 forcingWeightA0417
      forcingWeightB0417 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `418`. Computed during
elaboration. -/
def forcingWeightA0418 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 418)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `418`. Computed during
elaboration. -/
def forcingWeightB0418 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 418)

/-- The stored weights of the row `418` pass the kernel test. -/
theorem forcingWeight_check0418 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 418 forcingWeightA0418
      forcingWeightB0418 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `419`. Computed during
elaboration. -/
def forcingWeightA0419 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 419)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `419`. Computed during
elaboration. -/
def forcingWeightB0419 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 419)

/-- The stored weights of the row `419` pass the kernel test. -/
theorem forcingWeight_check0419 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 419 forcingWeightA0419
      forcingWeightB0419 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `420`. Computed during
elaboration. -/
def forcingWeightA0420 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 420)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `420`. Computed during
elaboration. -/
def forcingWeightB0420 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 420)

/-- The stored weights of the row `420` pass the kernel test. -/
theorem forcingWeight_check0420 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 420 forcingWeightA0420
      forcingWeightB0420 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `421`. Computed during
elaboration. -/
def forcingWeightA0421 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 421)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `421`. Computed during
elaboration. -/
def forcingWeightB0421 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 421)

/-- The stored weights of the row `421` pass the kernel test. -/
theorem forcingWeight_check0421 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 421 forcingWeightA0421
      forcingWeightB0421 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `422`. Computed during
elaboration. -/
def forcingWeightA0422 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 422)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `422`. Computed during
elaboration. -/
def forcingWeightB0422 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 422)

/-- The stored weights of the row `422` pass the kernel test. -/
theorem forcingWeight_check0422 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 422 forcingWeightA0422
      forcingWeightB0422 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `423`. Computed during
elaboration. -/
def forcingWeightA0423 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 423)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `423`. Computed during
elaboration. -/
def forcingWeightB0423 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 423)

/-- The stored weights of the row `423` pass the kernel test. -/
theorem forcingWeight_check0423 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 423 forcingWeightA0423
      forcingWeightB0423 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `424`. Computed during
elaboration. -/
def forcingWeightA0424 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 424)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `424`. Computed during
elaboration. -/
def forcingWeightB0424 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 424)

/-- The stored weights of the row `424` pass the kernel test. -/
theorem forcingWeight_check0424 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 424 forcingWeightA0424
      forcingWeightB0424 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `425`. Computed during
elaboration. -/
def forcingWeightA0425 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 425)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `425`. Computed during
elaboration. -/
def forcingWeightB0425 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 425)

/-- The stored weights of the row `425` pass the kernel test. -/
theorem forcingWeight_check0425 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 425 forcingWeightA0425
      forcingWeightB0425 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `426`. Computed during
elaboration. -/
def forcingWeightA0426 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 426)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `426`. Computed during
elaboration. -/
def forcingWeightB0426 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 426)

/-- The stored weights of the row `426` pass the kernel test. -/
theorem forcingWeight_check0426 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 426 forcingWeightA0426
      forcingWeightB0426 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `427`. Computed during
elaboration. -/
def forcingWeightA0427 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 427)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `427`. Computed during
elaboration. -/
def forcingWeightB0427 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 427)

/-- The stored weights of the row `427` pass the kernel test. -/
theorem forcingWeight_check0427 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 427 forcingWeightA0427
      forcingWeightB0427 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `428`. Computed during
elaboration. -/
def forcingWeightA0428 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 428)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `428`. Computed during
elaboration. -/
def forcingWeightB0428 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 428)

/-- The stored weights of the row `428` pass the kernel test. -/
theorem forcingWeight_check0428 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 428 forcingWeightA0428
      forcingWeightB0428 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `429`. Computed during
elaboration. -/
def forcingWeightA0429 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 429)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `429`. Computed during
elaboration. -/
def forcingWeightB0429 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 429)

/-- The stored weights of the row `429` pass the kernel test. -/
theorem forcingWeight_check0429 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 429 forcingWeightA0429
      forcingWeightB0429 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `430`. Computed during
elaboration. -/
def forcingWeightA0430 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 430)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `430`. Computed during
elaboration. -/
def forcingWeightB0430 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 430)

/-- The stored weights of the row `430` pass the kernel test. -/
theorem forcingWeight_check0430 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 430 forcingWeightA0430
      forcingWeightB0430 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `431`. Computed during
elaboration. -/
def forcingWeightA0431 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 431)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `431`. Computed during
elaboration. -/
def forcingWeightB0431 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 431)

/-- The stored weights of the row `431` pass the kernel test. -/
theorem forcingWeight_check0431 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 431 forcingWeightA0431
      forcingWeightB0431 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `432`. Computed during
elaboration. -/
def forcingWeightA0432 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 432)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `432`. Computed during
elaboration. -/
def forcingWeightB0432 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 432)

/-- The stored weights of the row `432` pass the kernel test. -/
theorem forcingWeight_check0432 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 432 forcingWeightA0432
      forcingWeightB0432 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `433`. Computed during
elaboration. -/
def forcingWeightA0433 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 433)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `433`. Computed during
elaboration. -/
def forcingWeightB0433 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 433)

/-- The stored weights of the row `433` pass the kernel test. -/
theorem forcingWeight_check0433 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 433 forcingWeightA0433
      forcingWeightB0433 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `434`. Computed during
elaboration. -/
def forcingWeightA0434 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 434)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `434`. Computed during
elaboration. -/
def forcingWeightB0434 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 434)

/-- The stored weights of the row `434` pass the kernel test. -/
theorem forcingWeight_check0434 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 434 forcingWeightA0434
      forcingWeightB0434 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `435`. Computed during
elaboration. -/
def forcingWeightA0435 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 435)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `435`. Computed during
elaboration. -/
def forcingWeightB0435 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 435)

/-- The stored weights of the row `435` pass the kernel test. -/
theorem forcingWeight_check0435 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 435 forcingWeightA0435
      forcingWeightB0435 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `436`. Computed during
elaboration. -/
def forcingWeightA0436 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 436)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `436`. Computed during
elaboration. -/
def forcingWeightB0436 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 436)

/-- The stored weights of the row `436` pass the kernel test. -/
theorem forcingWeight_check0436 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 436 forcingWeightA0436
      forcingWeightB0436 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `437`. Computed during
elaboration. -/
def forcingWeightA0437 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 437)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `437`. Computed during
elaboration. -/
def forcingWeightB0437 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 437)

/-- The stored weights of the row `437` pass the kernel test. -/
theorem forcingWeight_check0437 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 437 forcingWeightA0437
      forcingWeightB0437 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `438`. Computed during
elaboration. -/
def forcingWeightA0438 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 438)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `438`. Computed during
elaboration. -/
def forcingWeightB0438 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 438)

/-- The stored weights of the row `438` pass the kernel test. -/
theorem forcingWeight_check0438 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 438 forcingWeightA0438
      forcingWeightB0438 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `439`. Computed during
elaboration. -/
def forcingWeightA0439 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 439)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `439`. Computed during
elaboration. -/
def forcingWeightB0439 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 439)

/-- The stored weights of the row `439` pass the kernel test. -/
theorem forcingWeight_check0439 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 439 forcingWeightA0439
      forcingWeightB0439 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `440`. Computed during
elaboration. -/
def forcingWeightA0440 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 440)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `440`. Computed during
elaboration. -/
def forcingWeightB0440 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 440)

/-- The stored weights of the row `440` pass the kernel test. -/
theorem forcingWeight_check0440 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 440 forcingWeightA0440
      forcingWeightB0440 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `441`. Computed during
elaboration. -/
def forcingWeightA0441 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 441)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `441`. Computed during
elaboration. -/
def forcingWeightB0441 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 441)

/-- The stored weights of the row `441` pass the kernel test. -/
theorem forcingWeight_check0441 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 441 forcingWeightA0441
      forcingWeightB0441 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `442`. Computed during
elaboration. -/
def forcingWeightA0442 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 442)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `442`. Computed during
elaboration. -/
def forcingWeightB0442 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 442)

/-- The stored weights of the row `442` pass the kernel test. -/
theorem forcingWeight_check0442 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 442 forcingWeightA0442
      forcingWeightB0442 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `443`. Computed during
elaboration. -/
def forcingWeightA0443 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 443)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `443`. Computed during
elaboration. -/
def forcingWeightB0443 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 443)

/-- The stored weights of the row `443` pass the kernel test. -/
theorem forcingWeight_check0443 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 443 forcingWeightA0443
      forcingWeightB0443 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `444`. Computed during
elaboration. -/
def forcingWeightA0444 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 444)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `444`. Computed during
elaboration. -/
def forcingWeightB0444 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 444)

/-- The stored weights of the row `444` pass the kernel test. -/
theorem forcingWeight_check0444 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 444 forcingWeightA0444
      forcingWeightB0444 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `445`. Computed during
elaboration. -/
def forcingWeightA0445 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 445)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `445`. Computed during
elaboration. -/
def forcingWeightB0445 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 445)

/-- The stored weights of the row `445` pass the kernel test. -/
theorem forcingWeight_check0445 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 445 forcingWeightA0445
      forcingWeightB0445 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `446`. Computed during
elaboration. -/
def forcingWeightA0446 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 446)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `446`. Computed during
elaboration. -/
def forcingWeightB0446 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 446)

/-- The stored weights of the row `446` pass the kernel test. -/
theorem forcingWeight_check0446 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 446 forcingWeightA0446
      forcingWeightB0446 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `447`. Computed during
elaboration. -/
def forcingWeightA0447 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 447)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `447`. Computed during
elaboration. -/
def forcingWeightB0447 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 447)

/-- The stored weights of the row `447` pass the kernel test. -/
theorem forcingWeight_check0447 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 447 forcingWeightA0447
      forcingWeightB0447 = true := by
  cega

/-- The stored numerators `a` of the rows `416` to `447`. -/
def forcingWeightAs13 : List ℕ := [
  forcingWeightA0416, forcingWeightA0417, forcingWeightA0418, forcingWeightA0419,
  forcingWeightA0420, forcingWeightA0421, forcingWeightA0422, forcingWeightA0423,
  forcingWeightA0424, forcingWeightA0425, forcingWeightA0426, forcingWeightA0427,
  forcingWeightA0428, forcingWeightA0429, forcingWeightA0430, forcingWeightA0431,
  forcingWeightA0432, forcingWeightA0433, forcingWeightA0434, forcingWeightA0435,
  forcingWeightA0436, forcingWeightA0437, forcingWeightA0438, forcingWeightA0439,
  forcingWeightA0440, forcingWeightA0441, forcingWeightA0442, forcingWeightA0443,
  forcingWeightA0444, forcingWeightA0445, forcingWeightA0446, forcingWeightA0447]

/-- The stored numerators `b` of the rows `416` to `447`. -/
def forcingWeightBs13 : List ℕ := [
  forcingWeightB0416, forcingWeightB0417, forcingWeightB0418, forcingWeightB0419,
  forcingWeightB0420, forcingWeightB0421, forcingWeightB0422, forcingWeightB0423,
  forcingWeightB0424, forcingWeightB0425, forcingWeightB0426, forcingWeightB0427,
  forcingWeightB0428, forcingWeightB0429, forcingWeightB0430, forcingWeightB0431,
  forcingWeightB0432, forcingWeightB0433, forcingWeightB0434, forcingWeightB0435,
  forcingWeightB0436, forcingWeightB0437, forcingWeightB0438, forcingWeightB0439,
  forcingWeightB0440, forcingWeightB0441, forcingWeightB0442, forcingWeightB0443,
  forcingWeightB0444, forcingWeightB0445, forcingWeightB0446, forcingWeightB0447]

/-- The rows `416` to `447` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check13 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (416 + r)
      (forcingWeightAs13.getD r 0) (forcingWeightBs13.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0416
  · exact forcingWeight_check0417
  · exact forcingWeight_check0418
  · exact forcingWeight_check0419
  · exact forcingWeight_check0420
  · exact forcingWeight_check0421
  · exact forcingWeight_check0422
  · exact forcingWeight_check0423
  · exact forcingWeight_check0424
  · exact forcingWeight_check0425
  · exact forcingWeight_check0426
  · exact forcingWeight_check0427
  · exact forcingWeight_check0428
  · exact forcingWeight_check0429
  · exact forcingWeight_check0430
  · exact forcingWeight_check0431
  · exact forcingWeight_check0432
  · exact forcingWeight_check0433
  · exact forcingWeight_check0434
  · exact forcingWeight_check0435
  · exact forcingWeight_check0436
  · exact forcingWeight_check0437
  · exact forcingWeight_check0438
  · exact forcingWeight_check0439
  · exact forcingWeight_check0440
  · exact forcingWeight_check0441
  · exact forcingWeight_check0442
  · exact forcingWeight_check0443
  · exact forcingWeight_check0444
  · exact forcingWeight_check0445
  · exact forcingWeight_check0446
  · exact forcingWeight_check0447

end NavierStokes.Nonuniqueness.Exact.November
