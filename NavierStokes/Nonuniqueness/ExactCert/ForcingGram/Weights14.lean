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
# The weights of the rows `448` to `479` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `448` to `479`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0448` to `forcingWeightA0479`, `forcingWeightB0448` to
  `forcingWeightB0479`: the stored numerators.
* `forcingWeight_check0448` to `forcingWeight_check0479`: the rows pass the test.
* `forcingWeightAs14`, `forcingWeightBs14`, `forcingWeights_check14`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `448`. Computed during
elaboration. -/
def forcingWeightA0448 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 448)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `448`. Computed during
elaboration. -/
def forcingWeightB0448 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 448)

/-- The stored weights of the row `448` pass the kernel test. -/
theorem forcingWeight_check0448 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 448 forcingWeightA0448
      forcingWeightB0448 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `449`. Computed during
elaboration. -/
def forcingWeightA0449 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 449)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `449`. Computed during
elaboration. -/
def forcingWeightB0449 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 449)

/-- The stored weights of the row `449` pass the kernel test. -/
theorem forcingWeight_check0449 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 449 forcingWeightA0449
      forcingWeightB0449 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `450`. Computed during
elaboration. -/
def forcingWeightA0450 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 450)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `450`. Computed during
elaboration. -/
def forcingWeightB0450 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 450)

/-- The stored weights of the row `450` pass the kernel test. -/
theorem forcingWeight_check0450 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 450 forcingWeightA0450
      forcingWeightB0450 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `451`. Computed during
elaboration. -/
def forcingWeightA0451 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 451)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `451`. Computed during
elaboration. -/
def forcingWeightB0451 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 451)

/-- The stored weights of the row `451` pass the kernel test. -/
theorem forcingWeight_check0451 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 451 forcingWeightA0451
      forcingWeightB0451 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `452`. Computed during
elaboration. -/
def forcingWeightA0452 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 452)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `452`. Computed during
elaboration. -/
def forcingWeightB0452 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 452)

/-- The stored weights of the row `452` pass the kernel test. -/
theorem forcingWeight_check0452 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 452 forcingWeightA0452
      forcingWeightB0452 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `453`. Computed during
elaboration. -/
def forcingWeightA0453 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 453)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `453`. Computed during
elaboration. -/
def forcingWeightB0453 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 453)

/-- The stored weights of the row `453` pass the kernel test. -/
theorem forcingWeight_check0453 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 453 forcingWeightA0453
      forcingWeightB0453 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `454`. Computed during
elaboration. -/
def forcingWeightA0454 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 454)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `454`. Computed during
elaboration. -/
def forcingWeightB0454 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 454)

/-- The stored weights of the row `454` pass the kernel test. -/
theorem forcingWeight_check0454 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 454 forcingWeightA0454
      forcingWeightB0454 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `455`. Computed during
elaboration. -/
def forcingWeightA0455 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 455)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `455`. Computed during
elaboration. -/
def forcingWeightB0455 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 455)

/-- The stored weights of the row `455` pass the kernel test. -/
theorem forcingWeight_check0455 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 455 forcingWeightA0455
      forcingWeightB0455 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `456`. Computed during
elaboration. -/
def forcingWeightA0456 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 456)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `456`. Computed during
elaboration. -/
def forcingWeightB0456 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 456)

/-- The stored weights of the row `456` pass the kernel test. -/
theorem forcingWeight_check0456 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 456 forcingWeightA0456
      forcingWeightB0456 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `457`. Computed during
elaboration. -/
def forcingWeightA0457 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 457)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `457`. Computed during
elaboration. -/
def forcingWeightB0457 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 457)

/-- The stored weights of the row `457` pass the kernel test. -/
theorem forcingWeight_check0457 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 457 forcingWeightA0457
      forcingWeightB0457 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `458`. Computed during
elaboration. -/
def forcingWeightA0458 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 458)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `458`. Computed during
elaboration. -/
def forcingWeightB0458 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 458)

/-- The stored weights of the row `458` pass the kernel test. -/
theorem forcingWeight_check0458 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 458 forcingWeightA0458
      forcingWeightB0458 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `459`. Computed during
elaboration. -/
def forcingWeightA0459 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 459)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `459`. Computed during
elaboration. -/
def forcingWeightB0459 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 459)

/-- The stored weights of the row `459` pass the kernel test. -/
theorem forcingWeight_check0459 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 459 forcingWeightA0459
      forcingWeightB0459 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `460`. Computed during
elaboration. -/
def forcingWeightA0460 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 460)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `460`. Computed during
elaboration. -/
def forcingWeightB0460 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 460)

/-- The stored weights of the row `460` pass the kernel test. -/
theorem forcingWeight_check0460 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 460 forcingWeightA0460
      forcingWeightB0460 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `461`. Computed during
elaboration. -/
def forcingWeightA0461 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 461)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `461`. Computed during
elaboration. -/
def forcingWeightB0461 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 461)

/-- The stored weights of the row `461` pass the kernel test. -/
theorem forcingWeight_check0461 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 461 forcingWeightA0461
      forcingWeightB0461 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `462`. Computed during
elaboration. -/
def forcingWeightA0462 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 462)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `462`. Computed during
elaboration. -/
def forcingWeightB0462 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 462)

/-- The stored weights of the row `462` pass the kernel test. -/
theorem forcingWeight_check0462 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 462 forcingWeightA0462
      forcingWeightB0462 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `463`. Computed during
elaboration. -/
def forcingWeightA0463 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 463)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `463`. Computed during
elaboration. -/
def forcingWeightB0463 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 463)

/-- The stored weights of the row `463` pass the kernel test. -/
theorem forcingWeight_check0463 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 463 forcingWeightA0463
      forcingWeightB0463 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `464`. Computed during
elaboration. -/
def forcingWeightA0464 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 464)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `464`. Computed during
elaboration. -/
def forcingWeightB0464 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 464)

/-- The stored weights of the row `464` pass the kernel test. -/
theorem forcingWeight_check0464 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 464 forcingWeightA0464
      forcingWeightB0464 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `465`. Computed during
elaboration. -/
def forcingWeightA0465 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 465)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `465`. Computed during
elaboration. -/
def forcingWeightB0465 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 465)

/-- The stored weights of the row `465` pass the kernel test. -/
theorem forcingWeight_check0465 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 465 forcingWeightA0465
      forcingWeightB0465 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `466`. Computed during
elaboration. -/
def forcingWeightA0466 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 466)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `466`. Computed during
elaboration. -/
def forcingWeightB0466 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 466)

/-- The stored weights of the row `466` pass the kernel test. -/
theorem forcingWeight_check0466 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 466 forcingWeightA0466
      forcingWeightB0466 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `467`. Computed during
elaboration. -/
def forcingWeightA0467 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 467)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `467`. Computed during
elaboration. -/
def forcingWeightB0467 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 467)

/-- The stored weights of the row `467` pass the kernel test. -/
theorem forcingWeight_check0467 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 467 forcingWeightA0467
      forcingWeightB0467 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `468`. Computed during
elaboration. -/
def forcingWeightA0468 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 468)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `468`. Computed during
elaboration. -/
def forcingWeightB0468 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 468)

/-- The stored weights of the row `468` pass the kernel test. -/
theorem forcingWeight_check0468 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 468 forcingWeightA0468
      forcingWeightB0468 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `469`. Computed during
elaboration. -/
def forcingWeightA0469 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 469)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `469`. Computed during
elaboration. -/
def forcingWeightB0469 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 469)

/-- The stored weights of the row `469` pass the kernel test. -/
theorem forcingWeight_check0469 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 469 forcingWeightA0469
      forcingWeightB0469 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `470`. Computed during
elaboration. -/
def forcingWeightA0470 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 470)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `470`. Computed during
elaboration. -/
def forcingWeightB0470 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 470)

/-- The stored weights of the row `470` pass the kernel test. -/
theorem forcingWeight_check0470 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 470 forcingWeightA0470
      forcingWeightB0470 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `471`. Computed during
elaboration. -/
def forcingWeightA0471 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 471)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `471`. Computed during
elaboration. -/
def forcingWeightB0471 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 471)

/-- The stored weights of the row `471` pass the kernel test. -/
theorem forcingWeight_check0471 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 471 forcingWeightA0471
      forcingWeightB0471 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `472`. Computed during
elaboration. -/
def forcingWeightA0472 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 472)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `472`. Computed during
elaboration. -/
def forcingWeightB0472 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 472)

/-- The stored weights of the row `472` pass the kernel test. -/
theorem forcingWeight_check0472 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 472 forcingWeightA0472
      forcingWeightB0472 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `473`. Computed during
elaboration. -/
def forcingWeightA0473 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 473)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `473`. Computed during
elaboration. -/
def forcingWeightB0473 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 473)

/-- The stored weights of the row `473` pass the kernel test. -/
theorem forcingWeight_check0473 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 473 forcingWeightA0473
      forcingWeightB0473 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `474`. Computed during
elaboration. -/
def forcingWeightA0474 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 474)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `474`. Computed during
elaboration. -/
def forcingWeightB0474 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 474)

/-- The stored weights of the row `474` pass the kernel test. -/
theorem forcingWeight_check0474 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 474 forcingWeightA0474
      forcingWeightB0474 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `475`. Computed during
elaboration. -/
def forcingWeightA0475 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 475)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `475`. Computed during
elaboration. -/
def forcingWeightB0475 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 475)

/-- The stored weights of the row `475` pass the kernel test. -/
theorem forcingWeight_check0475 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 475 forcingWeightA0475
      forcingWeightB0475 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `476`. Computed during
elaboration. -/
def forcingWeightA0476 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 476)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `476`. Computed during
elaboration. -/
def forcingWeightB0476 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 476)

/-- The stored weights of the row `476` pass the kernel test. -/
theorem forcingWeight_check0476 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 476 forcingWeightA0476
      forcingWeightB0476 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `477`. Computed during
elaboration. -/
def forcingWeightA0477 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 477)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `477`. Computed during
elaboration. -/
def forcingWeightB0477 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 477)

/-- The stored weights of the row `477` pass the kernel test. -/
theorem forcingWeight_check0477 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 477 forcingWeightA0477
      forcingWeightB0477 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `478`. Computed during
elaboration. -/
def forcingWeightA0478 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 478)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `478`. Computed during
elaboration. -/
def forcingWeightB0478 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 478)

/-- The stored weights of the row `478` pass the kernel test. -/
theorem forcingWeight_check0478 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 478 forcingWeightA0478
      forcingWeightB0478 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `479`. Computed during
elaboration. -/
def forcingWeightA0479 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 479)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `479`. Computed during
elaboration. -/
def forcingWeightB0479 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 479)

/-- The stored weights of the row `479` pass the kernel test. -/
theorem forcingWeight_check0479 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 479 forcingWeightA0479
      forcingWeightB0479 = true := by
  cega

/-- The stored numerators `a` of the rows `448` to `479`. -/
def forcingWeightAs14 : List ℕ := [
  forcingWeightA0448, forcingWeightA0449, forcingWeightA0450, forcingWeightA0451,
  forcingWeightA0452, forcingWeightA0453, forcingWeightA0454, forcingWeightA0455,
  forcingWeightA0456, forcingWeightA0457, forcingWeightA0458, forcingWeightA0459,
  forcingWeightA0460, forcingWeightA0461, forcingWeightA0462, forcingWeightA0463,
  forcingWeightA0464, forcingWeightA0465, forcingWeightA0466, forcingWeightA0467,
  forcingWeightA0468, forcingWeightA0469, forcingWeightA0470, forcingWeightA0471,
  forcingWeightA0472, forcingWeightA0473, forcingWeightA0474, forcingWeightA0475,
  forcingWeightA0476, forcingWeightA0477, forcingWeightA0478, forcingWeightA0479]

/-- The stored numerators `b` of the rows `448` to `479`. -/
def forcingWeightBs14 : List ℕ := [
  forcingWeightB0448, forcingWeightB0449, forcingWeightB0450, forcingWeightB0451,
  forcingWeightB0452, forcingWeightB0453, forcingWeightB0454, forcingWeightB0455,
  forcingWeightB0456, forcingWeightB0457, forcingWeightB0458, forcingWeightB0459,
  forcingWeightB0460, forcingWeightB0461, forcingWeightB0462, forcingWeightB0463,
  forcingWeightB0464, forcingWeightB0465, forcingWeightB0466, forcingWeightB0467,
  forcingWeightB0468, forcingWeightB0469, forcingWeightB0470, forcingWeightB0471,
  forcingWeightB0472, forcingWeightB0473, forcingWeightB0474, forcingWeightB0475,
  forcingWeightB0476, forcingWeightB0477, forcingWeightB0478, forcingWeightB0479]

/-- The rows `448` to `479` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check14 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (448 + r)
      (forcingWeightAs14.getD r 0) (forcingWeightBs14.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0448
  · exact forcingWeight_check0449
  · exact forcingWeight_check0450
  · exact forcingWeight_check0451
  · exact forcingWeight_check0452
  · exact forcingWeight_check0453
  · exact forcingWeight_check0454
  · exact forcingWeight_check0455
  · exact forcingWeight_check0456
  · exact forcingWeight_check0457
  · exact forcingWeight_check0458
  · exact forcingWeight_check0459
  · exact forcingWeight_check0460
  · exact forcingWeight_check0461
  · exact forcingWeight_check0462
  · exact forcingWeight_check0463
  · exact forcingWeight_check0464
  · exact forcingWeight_check0465
  · exact forcingWeight_check0466
  · exact forcingWeight_check0467
  · exact forcingWeight_check0468
  · exact forcingWeight_check0469
  · exact forcingWeight_check0470
  · exact forcingWeight_check0471
  · exact forcingWeight_check0472
  · exact forcingWeight_check0473
  · exact forcingWeight_check0474
  · exact forcingWeight_check0475
  · exact forcingWeight_check0476
  · exact forcingWeight_check0477
  · exact forcingWeight_check0478
  · exact forcingWeight_check0479

end NavierStokes.Nonuniqueness.Exact.November
