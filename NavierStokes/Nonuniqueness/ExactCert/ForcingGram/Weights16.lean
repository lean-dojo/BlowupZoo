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
# The weights of the rows `512` to `543` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `512` to `543`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0512` to `forcingWeightA0543`, `forcingWeightB0512` to
  `forcingWeightB0543`: the stored numerators.
* `forcingWeight_check0512` to `forcingWeight_check0543`: the rows pass the test.
* `forcingWeightAs16`, `forcingWeightBs16`, `forcingWeights_check16`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `512`. Computed during
elaboration. -/
def forcingWeightA0512 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 512)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `512`. Computed during
elaboration. -/
def forcingWeightB0512 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 512)

/-- The stored weights of the row `512` pass the kernel test. -/
theorem forcingWeight_check0512 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 512 forcingWeightA0512
      forcingWeightB0512 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `513`. Computed during
elaboration. -/
def forcingWeightA0513 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 513)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `513`. Computed during
elaboration. -/
def forcingWeightB0513 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 513)

/-- The stored weights of the row `513` pass the kernel test. -/
theorem forcingWeight_check0513 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 513 forcingWeightA0513
      forcingWeightB0513 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `514`. Computed during
elaboration. -/
def forcingWeightA0514 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 514)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `514`. Computed during
elaboration. -/
def forcingWeightB0514 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 514)

/-- The stored weights of the row `514` pass the kernel test. -/
theorem forcingWeight_check0514 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 514 forcingWeightA0514
      forcingWeightB0514 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `515`. Computed during
elaboration. -/
def forcingWeightA0515 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 515)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `515`. Computed during
elaboration. -/
def forcingWeightB0515 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 515)

/-- The stored weights of the row `515` pass the kernel test. -/
theorem forcingWeight_check0515 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 515 forcingWeightA0515
      forcingWeightB0515 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `516`. Computed during
elaboration. -/
def forcingWeightA0516 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 516)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `516`. Computed during
elaboration. -/
def forcingWeightB0516 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 516)

/-- The stored weights of the row `516` pass the kernel test. -/
theorem forcingWeight_check0516 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 516 forcingWeightA0516
      forcingWeightB0516 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `517`. Computed during
elaboration. -/
def forcingWeightA0517 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 517)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `517`. Computed during
elaboration. -/
def forcingWeightB0517 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 517)

/-- The stored weights of the row `517` pass the kernel test. -/
theorem forcingWeight_check0517 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 517 forcingWeightA0517
      forcingWeightB0517 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `518`. Computed during
elaboration. -/
def forcingWeightA0518 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 518)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `518`. Computed during
elaboration. -/
def forcingWeightB0518 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 518)

/-- The stored weights of the row `518` pass the kernel test. -/
theorem forcingWeight_check0518 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 518 forcingWeightA0518
      forcingWeightB0518 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `519`. Computed during
elaboration. -/
def forcingWeightA0519 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 519)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `519`. Computed during
elaboration. -/
def forcingWeightB0519 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 519)

/-- The stored weights of the row `519` pass the kernel test. -/
theorem forcingWeight_check0519 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 519 forcingWeightA0519
      forcingWeightB0519 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `520`. Computed during
elaboration. -/
def forcingWeightA0520 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 520)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `520`. Computed during
elaboration. -/
def forcingWeightB0520 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 520)

/-- The stored weights of the row `520` pass the kernel test. -/
theorem forcingWeight_check0520 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 520 forcingWeightA0520
      forcingWeightB0520 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `521`. Computed during
elaboration. -/
def forcingWeightA0521 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 521)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `521`. Computed during
elaboration. -/
def forcingWeightB0521 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 521)

/-- The stored weights of the row `521` pass the kernel test. -/
theorem forcingWeight_check0521 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 521 forcingWeightA0521
      forcingWeightB0521 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `522`. Computed during
elaboration. -/
def forcingWeightA0522 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 522)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `522`. Computed during
elaboration. -/
def forcingWeightB0522 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 522)

/-- The stored weights of the row `522` pass the kernel test. -/
theorem forcingWeight_check0522 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 522 forcingWeightA0522
      forcingWeightB0522 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `523`. Computed during
elaboration. -/
def forcingWeightA0523 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 523)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `523`. Computed during
elaboration. -/
def forcingWeightB0523 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 523)

/-- The stored weights of the row `523` pass the kernel test. -/
theorem forcingWeight_check0523 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 523 forcingWeightA0523
      forcingWeightB0523 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `524`. Computed during
elaboration. -/
def forcingWeightA0524 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 524)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `524`. Computed during
elaboration. -/
def forcingWeightB0524 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 524)

/-- The stored weights of the row `524` pass the kernel test. -/
theorem forcingWeight_check0524 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 524 forcingWeightA0524
      forcingWeightB0524 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `525`. Computed during
elaboration. -/
def forcingWeightA0525 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 525)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `525`. Computed during
elaboration. -/
def forcingWeightB0525 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 525)

/-- The stored weights of the row `525` pass the kernel test. -/
theorem forcingWeight_check0525 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 525 forcingWeightA0525
      forcingWeightB0525 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `526`. Computed during
elaboration. -/
def forcingWeightA0526 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 526)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `526`. Computed during
elaboration. -/
def forcingWeightB0526 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 526)

/-- The stored weights of the row `526` pass the kernel test. -/
theorem forcingWeight_check0526 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 526 forcingWeightA0526
      forcingWeightB0526 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `527`. Computed during
elaboration. -/
def forcingWeightA0527 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 527)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `527`. Computed during
elaboration. -/
def forcingWeightB0527 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 527)

/-- The stored weights of the row `527` pass the kernel test. -/
theorem forcingWeight_check0527 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 527 forcingWeightA0527
      forcingWeightB0527 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `528`. Computed during
elaboration. -/
def forcingWeightA0528 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 528)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `528`. Computed during
elaboration. -/
def forcingWeightB0528 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 528)

/-- The stored weights of the row `528` pass the kernel test. -/
theorem forcingWeight_check0528 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 528 forcingWeightA0528
      forcingWeightB0528 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `529`. Computed during
elaboration. -/
def forcingWeightA0529 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 529)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `529`. Computed during
elaboration. -/
def forcingWeightB0529 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 529)

/-- The stored weights of the row `529` pass the kernel test. -/
theorem forcingWeight_check0529 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 529 forcingWeightA0529
      forcingWeightB0529 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `530`. Computed during
elaboration. -/
def forcingWeightA0530 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 530)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `530`. Computed during
elaboration. -/
def forcingWeightB0530 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 530)

/-- The stored weights of the row `530` pass the kernel test. -/
theorem forcingWeight_check0530 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 530 forcingWeightA0530
      forcingWeightB0530 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `531`. Computed during
elaboration. -/
def forcingWeightA0531 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 531)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `531`. Computed during
elaboration. -/
def forcingWeightB0531 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 531)

/-- The stored weights of the row `531` pass the kernel test. -/
theorem forcingWeight_check0531 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 531 forcingWeightA0531
      forcingWeightB0531 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `532`. Computed during
elaboration. -/
def forcingWeightA0532 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 532)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `532`. Computed during
elaboration. -/
def forcingWeightB0532 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 532)

/-- The stored weights of the row `532` pass the kernel test. -/
theorem forcingWeight_check0532 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 532 forcingWeightA0532
      forcingWeightB0532 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `533`. Computed during
elaboration. -/
def forcingWeightA0533 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 533)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `533`. Computed during
elaboration. -/
def forcingWeightB0533 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 533)

/-- The stored weights of the row `533` pass the kernel test. -/
theorem forcingWeight_check0533 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 533 forcingWeightA0533
      forcingWeightB0533 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `534`. Computed during
elaboration. -/
def forcingWeightA0534 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 534)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `534`. Computed during
elaboration. -/
def forcingWeightB0534 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 534)

/-- The stored weights of the row `534` pass the kernel test. -/
theorem forcingWeight_check0534 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 534 forcingWeightA0534
      forcingWeightB0534 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `535`. Computed during
elaboration. -/
def forcingWeightA0535 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 535)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `535`. Computed during
elaboration. -/
def forcingWeightB0535 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 535)

/-- The stored weights of the row `535` pass the kernel test. -/
theorem forcingWeight_check0535 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 535 forcingWeightA0535
      forcingWeightB0535 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `536`. Computed during
elaboration. -/
def forcingWeightA0536 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 536)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `536`. Computed during
elaboration. -/
def forcingWeightB0536 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 536)

/-- The stored weights of the row `536` pass the kernel test. -/
theorem forcingWeight_check0536 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 536 forcingWeightA0536
      forcingWeightB0536 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `537`. Computed during
elaboration. -/
def forcingWeightA0537 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 537)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `537`. Computed during
elaboration. -/
def forcingWeightB0537 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 537)

/-- The stored weights of the row `537` pass the kernel test. -/
theorem forcingWeight_check0537 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 537 forcingWeightA0537
      forcingWeightB0537 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `538`. Computed during
elaboration. -/
def forcingWeightA0538 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 538)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `538`. Computed during
elaboration. -/
def forcingWeightB0538 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 538)

/-- The stored weights of the row `538` pass the kernel test. -/
theorem forcingWeight_check0538 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 538 forcingWeightA0538
      forcingWeightB0538 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `539`. Computed during
elaboration. -/
def forcingWeightA0539 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 539)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `539`. Computed during
elaboration. -/
def forcingWeightB0539 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 539)

/-- The stored weights of the row `539` pass the kernel test. -/
theorem forcingWeight_check0539 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 539 forcingWeightA0539
      forcingWeightB0539 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `540`. Computed during
elaboration. -/
def forcingWeightA0540 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 540)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `540`. Computed during
elaboration. -/
def forcingWeightB0540 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 540)

/-- The stored weights of the row `540` pass the kernel test. -/
theorem forcingWeight_check0540 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 540 forcingWeightA0540
      forcingWeightB0540 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `541`. Computed during
elaboration. -/
def forcingWeightA0541 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 541)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `541`. Computed during
elaboration. -/
def forcingWeightB0541 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 541)

/-- The stored weights of the row `541` pass the kernel test. -/
theorem forcingWeight_check0541 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 541 forcingWeightA0541
      forcingWeightB0541 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `542`. Computed during
elaboration. -/
def forcingWeightA0542 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 542)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `542`. Computed during
elaboration. -/
def forcingWeightB0542 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 542)

/-- The stored weights of the row `542` pass the kernel test. -/
theorem forcingWeight_check0542 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 542 forcingWeightA0542
      forcingWeightB0542 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `543`. Computed during
elaboration. -/
def forcingWeightA0543 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 543)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `543`. Computed during
elaboration. -/
def forcingWeightB0543 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 543)

/-- The stored weights of the row `543` pass the kernel test. -/
theorem forcingWeight_check0543 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 543 forcingWeightA0543
      forcingWeightB0543 = true := by
  cega

/-- The stored numerators `a` of the rows `512` to `543`. -/
def forcingWeightAs16 : List ℕ := [
  forcingWeightA0512, forcingWeightA0513, forcingWeightA0514, forcingWeightA0515,
  forcingWeightA0516, forcingWeightA0517, forcingWeightA0518, forcingWeightA0519,
  forcingWeightA0520, forcingWeightA0521, forcingWeightA0522, forcingWeightA0523,
  forcingWeightA0524, forcingWeightA0525, forcingWeightA0526, forcingWeightA0527,
  forcingWeightA0528, forcingWeightA0529, forcingWeightA0530, forcingWeightA0531,
  forcingWeightA0532, forcingWeightA0533, forcingWeightA0534, forcingWeightA0535,
  forcingWeightA0536, forcingWeightA0537, forcingWeightA0538, forcingWeightA0539,
  forcingWeightA0540, forcingWeightA0541, forcingWeightA0542, forcingWeightA0543]

/-- The stored numerators `b` of the rows `512` to `543`. -/
def forcingWeightBs16 : List ℕ := [
  forcingWeightB0512, forcingWeightB0513, forcingWeightB0514, forcingWeightB0515,
  forcingWeightB0516, forcingWeightB0517, forcingWeightB0518, forcingWeightB0519,
  forcingWeightB0520, forcingWeightB0521, forcingWeightB0522, forcingWeightB0523,
  forcingWeightB0524, forcingWeightB0525, forcingWeightB0526, forcingWeightB0527,
  forcingWeightB0528, forcingWeightB0529, forcingWeightB0530, forcingWeightB0531,
  forcingWeightB0532, forcingWeightB0533, forcingWeightB0534, forcingWeightB0535,
  forcingWeightB0536, forcingWeightB0537, forcingWeightB0538, forcingWeightB0539,
  forcingWeightB0540, forcingWeightB0541, forcingWeightB0542, forcingWeightB0543]

/-- The rows `512` to `543` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check16 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (512 + r)
      (forcingWeightAs16.getD r 0) (forcingWeightBs16.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0512
  · exact forcingWeight_check0513
  · exact forcingWeight_check0514
  · exact forcingWeight_check0515
  · exact forcingWeight_check0516
  · exact forcingWeight_check0517
  · exact forcingWeight_check0518
  · exact forcingWeight_check0519
  · exact forcingWeight_check0520
  · exact forcingWeight_check0521
  · exact forcingWeight_check0522
  · exact forcingWeight_check0523
  · exact forcingWeight_check0524
  · exact forcingWeight_check0525
  · exact forcingWeight_check0526
  · exact forcingWeight_check0527
  · exact forcingWeight_check0528
  · exact forcingWeight_check0529
  · exact forcingWeight_check0530
  · exact forcingWeight_check0531
  · exact forcingWeight_check0532
  · exact forcingWeight_check0533
  · exact forcingWeight_check0534
  · exact forcingWeight_check0535
  · exact forcingWeight_check0536
  · exact forcingWeight_check0537
  · exact forcingWeight_check0538
  · exact forcingWeight_check0539
  · exact forcingWeight_check0540
  · exact forcingWeight_check0541
  · exact forcingWeight_check0542
  · exact forcingWeight_check0543

end NavierStokes.Nonuniqueness.Exact.November
