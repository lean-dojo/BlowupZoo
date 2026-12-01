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
# The weights of the rows `480` to `511` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `480` to `511`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0480` to `forcingWeightA0511`, `forcingWeightB0480` to
  `forcingWeightB0511`: the stored numerators.
* `forcingWeight_check0480` to `forcingWeight_check0511`: the rows pass the test.
* `forcingWeightAs15`, `forcingWeightBs15`, `forcingWeights_check15`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `480`. Computed during
elaboration. -/
def forcingWeightA0480 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 480)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `480`. Computed during
elaboration. -/
def forcingWeightB0480 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 480)

/-- The stored weights of the row `480` pass the kernel test. -/
theorem forcingWeight_check0480 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 480 forcingWeightA0480
      forcingWeightB0480 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `481`. Computed during
elaboration. -/
def forcingWeightA0481 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 481)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `481`. Computed during
elaboration. -/
def forcingWeightB0481 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 481)

/-- The stored weights of the row `481` pass the kernel test. -/
theorem forcingWeight_check0481 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 481 forcingWeightA0481
      forcingWeightB0481 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `482`. Computed during
elaboration. -/
def forcingWeightA0482 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 482)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `482`. Computed during
elaboration. -/
def forcingWeightB0482 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 482)

/-- The stored weights of the row `482` pass the kernel test. -/
theorem forcingWeight_check0482 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 482 forcingWeightA0482
      forcingWeightB0482 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `483`. Computed during
elaboration. -/
def forcingWeightA0483 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 483)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `483`. Computed during
elaboration. -/
def forcingWeightB0483 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 483)

/-- The stored weights of the row `483` pass the kernel test. -/
theorem forcingWeight_check0483 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 483 forcingWeightA0483
      forcingWeightB0483 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `484`. Computed during
elaboration. -/
def forcingWeightA0484 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 484)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `484`. Computed during
elaboration. -/
def forcingWeightB0484 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 484)

/-- The stored weights of the row `484` pass the kernel test. -/
theorem forcingWeight_check0484 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 484 forcingWeightA0484
      forcingWeightB0484 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `485`. Computed during
elaboration. -/
def forcingWeightA0485 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 485)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `485`. Computed during
elaboration. -/
def forcingWeightB0485 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 485)

/-- The stored weights of the row `485` pass the kernel test. -/
theorem forcingWeight_check0485 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 485 forcingWeightA0485
      forcingWeightB0485 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `486`. Computed during
elaboration. -/
def forcingWeightA0486 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 486)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `486`. Computed during
elaboration. -/
def forcingWeightB0486 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 486)

/-- The stored weights of the row `486` pass the kernel test. -/
theorem forcingWeight_check0486 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 486 forcingWeightA0486
      forcingWeightB0486 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `487`. Computed during
elaboration. -/
def forcingWeightA0487 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 487)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `487`. Computed during
elaboration. -/
def forcingWeightB0487 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 487)

/-- The stored weights of the row `487` pass the kernel test. -/
theorem forcingWeight_check0487 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 487 forcingWeightA0487
      forcingWeightB0487 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `488`. Computed during
elaboration. -/
def forcingWeightA0488 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 488)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `488`. Computed during
elaboration. -/
def forcingWeightB0488 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 488)

/-- The stored weights of the row `488` pass the kernel test. -/
theorem forcingWeight_check0488 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 488 forcingWeightA0488
      forcingWeightB0488 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `489`. Computed during
elaboration. -/
def forcingWeightA0489 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 489)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `489`. Computed during
elaboration. -/
def forcingWeightB0489 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 489)

/-- The stored weights of the row `489` pass the kernel test. -/
theorem forcingWeight_check0489 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 489 forcingWeightA0489
      forcingWeightB0489 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `490`. Computed during
elaboration. -/
def forcingWeightA0490 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 490)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `490`. Computed during
elaboration. -/
def forcingWeightB0490 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 490)

/-- The stored weights of the row `490` pass the kernel test. -/
theorem forcingWeight_check0490 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 490 forcingWeightA0490
      forcingWeightB0490 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `491`. Computed during
elaboration. -/
def forcingWeightA0491 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 491)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `491`. Computed during
elaboration. -/
def forcingWeightB0491 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 491)

/-- The stored weights of the row `491` pass the kernel test. -/
theorem forcingWeight_check0491 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 491 forcingWeightA0491
      forcingWeightB0491 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `492`. Computed during
elaboration. -/
def forcingWeightA0492 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 492)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `492`. Computed during
elaboration. -/
def forcingWeightB0492 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 492)

/-- The stored weights of the row `492` pass the kernel test. -/
theorem forcingWeight_check0492 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 492 forcingWeightA0492
      forcingWeightB0492 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `493`. Computed during
elaboration. -/
def forcingWeightA0493 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 493)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `493`. Computed during
elaboration. -/
def forcingWeightB0493 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 493)

/-- The stored weights of the row `493` pass the kernel test. -/
theorem forcingWeight_check0493 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 493 forcingWeightA0493
      forcingWeightB0493 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `494`. Computed during
elaboration. -/
def forcingWeightA0494 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 494)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `494`. Computed during
elaboration. -/
def forcingWeightB0494 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 494)

/-- The stored weights of the row `494` pass the kernel test. -/
theorem forcingWeight_check0494 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 494 forcingWeightA0494
      forcingWeightB0494 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `495`. Computed during
elaboration. -/
def forcingWeightA0495 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 495)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `495`. Computed during
elaboration. -/
def forcingWeightB0495 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 495)

/-- The stored weights of the row `495` pass the kernel test. -/
theorem forcingWeight_check0495 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 495 forcingWeightA0495
      forcingWeightB0495 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `496`. Computed during
elaboration. -/
def forcingWeightA0496 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 496)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `496`. Computed during
elaboration. -/
def forcingWeightB0496 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 496)

/-- The stored weights of the row `496` pass the kernel test. -/
theorem forcingWeight_check0496 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 496 forcingWeightA0496
      forcingWeightB0496 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `497`. Computed during
elaboration. -/
def forcingWeightA0497 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 497)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `497`. Computed during
elaboration. -/
def forcingWeightB0497 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 497)

/-- The stored weights of the row `497` pass the kernel test. -/
theorem forcingWeight_check0497 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 497 forcingWeightA0497
      forcingWeightB0497 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `498`. Computed during
elaboration. -/
def forcingWeightA0498 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 498)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `498`. Computed during
elaboration. -/
def forcingWeightB0498 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 498)

/-- The stored weights of the row `498` pass the kernel test. -/
theorem forcingWeight_check0498 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 498 forcingWeightA0498
      forcingWeightB0498 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `499`. Computed during
elaboration. -/
def forcingWeightA0499 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 499)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `499`. Computed during
elaboration. -/
def forcingWeightB0499 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 499)

/-- The stored weights of the row `499` pass the kernel test. -/
theorem forcingWeight_check0499 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 499 forcingWeightA0499
      forcingWeightB0499 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `500`. Computed during
elaboration. -/
def forcingWeightA0500 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 500)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `500`. Computed during
elaboration. -/
def forcingWeightB0500 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 500)

/-- The stored weights of the row `500` pass the kernel test. -/
theorem forcingWeight_check0500 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 500 forcingWeightA0500
      forcingWeightB0500 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `501`. Computed during
elaboration. -/
def forcingWeightA0501 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 501)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `501`. Computed during
elaboration. -/
def forcingWeightB0501 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 501)

/-- The stored weights of the row `501` pass the kernel test. -/
theorem forcingWeight_check0501 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 501 forcingWeightA0501
      forcingWeightB0501 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `502`. Computed during
elaboration. -/
def forcingWeightA0502 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 502)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `502`. Computed during
elaboration. -/
def forcingWeightB0502 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 502)

/-- The stored weights of the row `502` pass the kernel test. -/
theorem forcingWeight_check0502 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 502 forcingWeightA0502
      forcingWeightB0502 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `503`. Computed during
elaboration. -/
def forcingWeightA0503 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 503)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `503`. Computed during
elaboration. -/
def forcingWeightB0503 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 503)

/-- The stored weights of the row `503` pass the kernel test. -/
theorem forcingWeight_check0503 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 503 forcingWeightA0503
      forcingWeightB0503 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `504`. Computed during
elaboration. -/
def forcingWeightA0504 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 504)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `504`. Computed during
elaboration. -/
def forcingWeightB0504 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 504)

/-- The stored weights of the row `504` pass the kernel test. -/
theorem forcingWeight_check0504 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 504 forcingWeightA0504
      forcingWeightB0504 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `505`. Computed during
elaboration. -/
def forcingWeightA0505 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 505)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `505`. Computed during
elaboration. -/
def forcingWeightB0505 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 505)

/-- The stored weights of the row `505` pass the kernel test. -/
theorem forcingWeight_check0505 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 505 forcingWeightA0505
      forcingWeightB0505 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `506`. Computed during
elaboration. -/
def forcingWeightA0506 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 506)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `506`. Computed during
elaboration. -/
def forcingWeightB0506 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 506)

/-- The stored weights of the row `506` pass the kernel test. -/
theorem forcingWeight_check0506 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 506 forcingWeightA0506
      forcingWeightB0506 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `507`. Computed during
elaboration. -/
def forcingWeightA0507 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 507)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `507`. Computed during
elaboration. -/
def forcingWeightB0507 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 507)

/-- The stored weights of the row `507` pass the kernel test. -/
theorem forcingWeight_check0507 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 507 forcingWeightA0507
      forcingWeightB0507 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `508`. Computed during
elaboration. -/
def forcingWeightA0508 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 508)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `508`. Computed during
elaboration. -/
def forcingWeightB0508 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 508)

/-- The stored weights of the row `508` pass the kernel test. -/
theorem forcingWeight_check0508 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 508 forcingWeightA0508
      forcingWeightB0508 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `509`. Computed during
elaboration. -/
def forcingWeightA0509 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 509)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `509`. Computed during
elaboration. -/
def forcingWeightB0509 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 509)

/-- The stored weights of the row `509` pass the kernel test. -/
theorem forcingWeight_check0509 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 509 forcingWeightA0509
      forcingWeightB0509 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `510`. Computed during
elaboration. -/
def forcingWeightA0510 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 510)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `510`. Computed during
elaboration. -/
def forcingWeightB0510 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 510)

/-- The stored weights of the row `510` pass the kernel test. -/
theorem forcingWeight_check0510 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 510 forcingWeightA0510
      forcingWeightB0510 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `511`. Computed during
elaboration. -/
def forcingWeightA0511 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 511)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `511`. Computed during
elaboration. -/
def forcingWeightB0511 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 511)

/-- The stored weights of the row `511` pass the kernel test. -/
theorem forcingWeight_check0511 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 511 forcingWeightA0511
      forcingWeightB0511 = true := by
  cega

/-- The stored numerators `a` of the rows `480` to `511`. -/
def forcingWeightAs15 : List ℕ := [
  forcingWeightA0480, forcingWeightA0481, forcingWeightA0482, forcingWeightA0483,
  forcingWeightA0484, forcingWeightA0485, forcingWeightA0486, forcingWeightA0487,
  forcingWeightA0488, forcingWeightA0489, forcingWeightA0490, forcingWeightA0491,
  forcingWeightA0492, forcingWeightA0493, forcingWeightA0494, forcingWeightA0495,
  forcingWeightA0496, forcingWeightA0497, forcingWeightA0498, forcingWeightA0499,
  forcingWeightA0500, forcingWeightA0501, forcingWeightA0502, forcingWeightA0503,
  forcingWeightA0504, forcingWeightA0505, forcingWeightA0506, forcingWeightA0507,
  forcingWeightA0508, forcingWeightA0509, forcingWeightA0510, forcingWeightA0511]

/-- The stored numerators `b` of the rows `480` to `511`. -/
def forcingWeightBs15 : List ℕ := [
  forcingWeightB0480, forcingWeightB0481, forcingWeightB0482, forcingWeightB0483,
  forcingWeightB0484, forcingWeightB0485, forcingWeightB0486, forcingWeightB0487,
  forcingWeightB0488, forcingWeightB0489, forcingWeightB0490, forcingWeightB0491,
  forcingWeightB0492, forcingWeightB0493, forcingWeightB0494, forcingWeightB0495,
  forcingWeightB0496, forcingWeightB0497, forcingWeightB0498, forcingWeightB0499,
  forcingWeightB0500, forcingWeightB0501, forcingWeightB0502, forcingWeightB0503,
  forcingWeightB0504, forcingWeightB0505, forcingWeightB0506, forcingWeightB0507,
  forcingWeightB0508, forcingWeightB0509, forcingWeightB0510, forcingWeightB0511]

/-- The rows `480` to `511` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check15 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (480 + r)
      (forcingWeightAs15.getD r 0) (forcingWeightBs15.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0480
  · exact forcingWeight_check0481
  · exact forcingWeight_check0482
  · exact forcingWeight_check0483
  · exact forcingWeight_check0484
  · exact forcingWeight_check0485
  · exact forcingWeight_check0486
  · exact forcingWeight_check0487
  · exact forcingWeight_check0488
  · exact forcingWeight_check0489
  · exact forcingWeight_check0490
  · exact forcingWeight_check0491
  · exact forcingWeight_check0492
  · exact forcingWeight_check0493
  · exact forcingWeight_check0494
  · exact forcingWeight_check0495
  · exact forcingWeight_check0496
  · exact forcingWeight_check0497
  · exact forcingWeight_check0498
  · exact forcingWeight_check0499
  · exact forcingWeight_check0500
  · exact forcingWeight_check0501
  · exact forcingWeight_check0502
  · exact forcingWeight_check0503
  · exact forcingWeight_check0504
  · exact forcingWeight_check0505
  · exact forcingWeight_check0506
  · exact forcingWeight_check0507
  · exact forcingWeight_check0508
  · exact forcingWeight_check0509
  · exact forcingWeight_check0510
  · exact forcingWeight_check0511

end NavierStokes.Nonuniqueness.Exact.November
