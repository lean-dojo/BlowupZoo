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
# The weights of the rows `544` to `575` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `544` to `575`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0544` to `forcingWeightA0575`, `forcingWeightB0544` to
  `forcingWeightB0575`: the stored numerators.
* `forcingWeight_check0544` to `forcingWeight_check0575`: the rows pass the test.
* `forcingWeightAs17`, `forcingWeightBs17`, `forcingWeights_check17`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `544`. Computed during
elaboration. -/
def forcingWeightA0544 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 544)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `544`. Computed during
elaboration. -/
def forcingWeightB0544 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 544)

/-- The stored weights of the row `544` pass the kernel test. -/
theorem forcingWeight_check0544 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 544 forcingWeightA0544
      forcingWeightB0544 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `545`. Computed during
elaboration. -/
def forcingWeightA0545 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 545)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `545`. Computed during
elaboration. -/
def forcingWeightB0545 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 545)

/-- The stored weights of the row `545` pass the kernel test. -/
theorem forcingWeight_check0545 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 545 forcingWeightA0545
      forcingWeightB0545 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `546`. Computed during
elaboration. -/
def forcingWeightA0546 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 546)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `546`. Computed during
elaboration. -/
def forcingWeightB0546 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 546)

/-- The stored weights of the row `546` pass the kernel test. -/
theorem forcingWeight_check0546 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 546 forcingWeightA0546
      forcingWeightB0546 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `547`. Computed during
elaboration. -/
def forcingWeightA0547 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 547)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `547`. Computed during
elaboration. -/
def forcingWeightB0547 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 547)

/-- The stored weights of the row `547` pass the kernel test. -/
theorem forcingWeight_check0547 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 547 forcingWeightA0547
      forcingWeightB0547 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `548`. Computed during
elaboration. -/
def forcingWeightA0548 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 548)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `548`. Computed during
elaboration. -/
def forcingWeightB0548 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 548)

/-- The stored weights of the row `548` pass the kernel test. -/
theorem forcingWeight_check0548 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 548 forcingWeightA0548
      forcingWeightB0548 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `549`. Computed during
elaboration. -/
def forcingWeightA0549 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 549)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `549`. Computed during
elaboration. -/
def forcingWeightB0549 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 549)

/-- The stored weights of the row `549` pass the kernel test. -/
theorem forcingWeight_check0549 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 549 forcingWeightA0549
      forcingWeightB0549 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `550`. Computed during
elaboration. -/
def forcingWeightA0550 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 550)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `550`. Computed during
elaboration. -/
def forcingWeightB0550 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 550)

/-- The stored weights of the row `550` pass the kernel test. -/
theorem forcingWeight_check0550 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 550 forcingWeightA0550
      forcingWeightB0550 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `551`. Computed during
elaboration. -/
def forcingWeightA0551 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 551)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `551`. Computed during
elaboration. -/
def forcingWeightB0551 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 551)

/-- The stored weights of the row `551` pass the kernel test. -/
theorem forcingWeight_check0551 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 551 forcingWeightA0551
      forcingWeightB0551 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `552`. Computed during
elaboration. -/
def forcingWeightA0552 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 552)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `552`. Computed during
elaboration. -/
def forcingWeightB0552 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 552)

/-- The stored weights of the row `552` pass the kernel test. -/
theorem forcingWeight_check0552 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 552 forcingWeightA0552
      forcingWeightB0552 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `553`. Computed during
elaboration. -/
def forcingWeightA0553 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 553)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `553`. Computed during
elaboration. -/
def forcingWeightB0553 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 553)

/-- The stored weights of the row `553` pass the kernel test. -/
theorem forcingWeight_check0553 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 553 forcingWeightA0553
      forcingWeightB0553 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `554`. Computed during
elaboration. -/
def forcingWeightA0554 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 554)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `554`. Computed during
elaboration. -/
def forcingWeightB0554 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 554)

/-- The stored weights of the row `554` pass the kernel test. -/
theorem forcingWeight_check0554 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 554 forcingWeightA0554
      forcingWeightB0554 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `555`. Computed during
elaboration. -/
def forcingWeightA0555 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 555)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `555`. Computed during
elaboration. -/
def forcingWeightB0555 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 555)

/-- The stored weights of the row `555` pass the kernel test. -/
theorem forcingWeight_check0555 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 555 forcingWeightA0555
      forcingWeightB0555 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `556`. Computed during
elaboration. -/
def forcingWeightA0556 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 556)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `556`. Computed during
elaboration. -/
def forcingWeightB0556 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 556)

/-- The stored weights of the row `556` pass the kernel test. -/
theorem forcingWeight_check0556 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 556 forcingWeightA0556
      forcingWeightB0556 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `557`. Computed during
elaboration. -/
def forcingWeightA0557 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 557)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `557`. Computed during
elaboration. -/
def forcingWeightB0557 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 557)

/-- The stored weights of the row `557` pass the kernel test. -/
theorem forcingWeight_check0557 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 557 forcingWeightA0557
      forcingWeightB0557 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `558`. Computed during
elaboration. -/
def forcingWeightA0558 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 558)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `558`. Computed during
elaboration. -/
def forcingWeightB0558 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 558)

/-- The stored weights of the row `558` pass the kernel test. -/
theorem forcingWeight_check0558 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 558 forcingWeightA0558
      forcingWeightB0558 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `559`. Computed during
elaboration. -/
def forcingWeightA0559 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 559)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `559`. Computed during
elaboration. -/
def forcingWeightB0559 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 559)

/-- The stored weights of the row `559` pass the kernel test. -/
theorem forcingWeight_check0559 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 559 forcingWeightA0559
      forcingWeightB0559 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `560`. Computed during
elaboration. -/
def forcingWeightA0560 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 560)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `560`. Computed during
elaboration. -/
def forcingWeightB0560 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 560)

/-- The stored weights of the row `560` pass the kernel test. -/
theorem forcingWeight_check0560 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 560 forcingWeightA0560
      forcingWeightB0560 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `561`. Computed during
elaboration. -/
def forcingWeightA0561 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 561)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `561`. Computed during
elaboration. -/
def forcingWeightB0561 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 561)

/-- The stored weights of the row `561` pass the kernel test. -/
theorem forcingWeight_check0561 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 561 forcingWeightA0561
      forcingWeightB0561 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `562`. Computed during
elaboration. -/
def forcingWeightA0562 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 562)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `562`. Computed during
elaboration. -/
def forcingWeightB0562 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 562)

/-- The stored weights of the row `562` pass the kernel test. -/
theorem forcingWeight_check0562 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 562 forcingWeightA0562
      forcingWeightB0562 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `563`. Computed during
elaboration. -/
def forcingWeightA0563 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 563)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `563`. Computed during
elaboration. -/
def forcingWeightB0563 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 563)

/-- The stored weights of the row `563` pass the kernel test. -/
theorem forcingWeight_check0563 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 563 forcingWeightA0563
      forcingWeightB0563 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `564`. Computed during
elaboration. -/
def forcingWeightA0564 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 564)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `564`. Computed during
elaboration. -/
def forcingWeightB0564 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 564)

/-- The stored weights of the row `564` pass the kernel test. -/
theorem forcingWeight_check0564 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 564 forcingWeightA0564
      forcingWeightB0564 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `565`. Computed during
elaboration. -/
def forcingWeightA0565 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 565)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `565`. Computed during
elaboration. -/
def forcingWeightB0565 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 565)

/-- The stored weights of the row `565` pass the kernel test. -/
theorem forcingWeight_check0565 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 565 forcingWeightA0565
      forcingWeightB0565 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `566`. Computed during
elaboration. -/
def forcingWeightA0566 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 566)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `566`. Computed during
elaboration. -/
def forcingWeightB0566 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 566)

/-- The stored weights of the row `566` pass the kernel test. -/
theorem forcingWeight_check0566 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 566 forcingWeightA0566
      forcingWeightB0566 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `567`. Computed during
elaboration. -/
def forcingWeightA0567 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 567)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `567`. Computed during
elaboration. -/
def forcingWeightB0567 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 567)

/-- The stored weights of the row `567` pass the kernel test. -/
theorem forcingWeight_check0567 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 567 forcingWeightA0567
      forcingWeightB0567 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `568`. Computed during
elaboration. -/
def forcingWeightA0568 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 568)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `568`. Computed during
elaboration. -/
def forcingWeightB0568 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 568)

/-- The stored weights of the row `568` pass the kernel test. -/
theorem forcingWeight_check0568 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 568 forcingWeightA0568
      forcingWeightB0568 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `569`. Computed during
elaboration. -/
def forcingWeightA0569 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 569)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `569`. Computed during
elaboration. -/
def forcingWeightB0569 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 569)

/-- The stored weights of the row `569` pass the kernel test. -/
theorem forcingWeight_check0569 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 569 forcingWeightA0569
      forcingWeightB0569 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `570`. Computed during
elaboration. -/
def forcingWeightA0570 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 570)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `570`. Computed during
elaboration. -/
def forcingWeightB0570 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 570)

/-- The stored weights of the row `570` pass the kernel test. -/
theorem forcingWeight_check0570 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 570 forcingWeightA0570
      forcingWeightB0570 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `571`. Computed during
elaboration. -/
def forcingWeightA0571 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 571)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `571`. Computed during
elaboration. -/
def forcingWeightB0571 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 571)

/-- The stored weights of the row `571` pass the kernel test. -/
theorem forcingWeight_check0571 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 571 forcingWeightA0571
      forcingWeightB0571 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `572`. Computed during
elaboration. -/
def forcingWeightA0572 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 572)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `572`. Computed during
elaboration. -/
def forcingWeightB0572 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 572)

/-- The stored weights of the row `572` pass the kernel test. -/
theorem forcingWeight_check0572 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 572 forcingWeightA0572
      forcingWeightB0572 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `573`. Computed during
elaboration. -/
def forcingWeightA0573 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 573)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `573`. Computed during
elaboration. -/
def forcingWeightB0573 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 573)

/-- The stored weights of the row `573` pass the kernel test. -/
theorem forcingWeight_check0573 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 573 forcingWeightA0573
      forcingWeightB0573 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `574`. Computed during
elaboration. -/
def forcingWeightA0574 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 574)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `574`. Computed during
elaboration. -/
def forcingWeightB0574 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 574)

/-- The stored weights of the row `574` pass the kernel test. -/
theorem forcingWeight_check0574 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 574 forcingWeightA0574
      forcingWeightB0574 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `575`. Computed during
elaboration. -/
def forcingWeightA0575 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 575)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `575`. Computed during
elaboration. -/
def forcingWeightB0575 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 575)

/-- The stored weights of the row `575` pass the kernel test. -/
theorem forcingWeight_check0575 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 575 forcingWeightA0575
      forcingWeightB0575 = true := by
  cega

/-- The stored numerators `a` of the rows `544` to `575`. -/
def forcingWeightAs17 : List ℕ := [
  forcingWeightA0544, forcingWeightA0545, forcingWeightA0546, forcingWeightA0547,
  forcingWeightA0548, forcingWeightA0549, forcingWeightA0550, forcingWeightA0551,
  forcingWeightA0552, forcingWeightA0553, forcingWeightA0554, forcingWeightA0555,
  forcingWeightA0556, forcingWeightA0557, forcingWeightA0558, forcingWeightA0559,
  forcingWeightA0560, forcingWeightA0561, forcingWeightA0562, forcingWeightA0563,
  forcingWeightA0564, forcingWeightA0565, forcingWeightA0566, forcingWeightA0567,
  forcingWeightA0568, forcingWeightA0569, forcingWeightA0570, forcingWeightA0571,
  forcingWeightA0572, forcingWeightA0573, forcingWeightA0574, forcingWeightA0575]

/-- The stored numerators `b` of the rows `544` to `575`. -/
def forcingWeightBs17 : List ℕ := [
  forcingWeightB0544, forcingWeightB0545, forcingWeightB0546, forcingWeightB0547,
  forcingWeightB0548, forcingWeightB0549, forcingWeightB0550, forcingWeightB0551,
  forcingWeightB0552, forcingWeightB0553, forcingWeightB0554, forcingWeightB0555,
  forcingWeightB0556, forcingWeightB0557, forcingWeightB0558, forcingWeightB0559,
  forcingWeightB0560, forcingWeightB0561, forcingWeightB0562, forcingWeightB0563,
  forcingWeightB0564, forcingWeightB0565, forcingWeightB0566, forcingWeightB0567,
  forcingWeightB0568, forcingWeightB0569, forcingWeightB0570, forcingWeightB0571,
  forcingWeightB0572, forcingWeightB0573, forcingWeightB0574, forcingWeightB0575]

/-- The rows `544` to `575` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check17 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (544 + r)
      (forcingWeightAs17.getD r 0) (forcingWeightBs17.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0544
  · exact forcingWeight_check0545
  · exact forcingWeight_check0546
  · exact forcingWeight_check0547
  · exact forcingWeight_check0548
  · exact forcingWeight_check0549
  · exact forcingWeight_check0550
  · exact forcingWeight_check0551
  · exact forcingWeight_check0552
  · exact forcingWeight_check0553
  · exact forcingWeight_check0554
  · exact forcingWeight_check0555
  · exact forcingWeight_check0556
  · exact forcingWeight_check0557
  · exact forcingWeight_check0558
  · exact forcingWeight_check0559
  · exact forcingWeight_check0560
  · exact forcingWeight_check0561
  · exact forcingWeight_check0562
  · exact forcingWeight_check0563
  · exact forcingWeight_check0564
  · exact forcingWeight_check0565
  · exact forcingWeight_check0566
  · exact forcingWeight_check0567
  · exact forcingWeight_check0568
  · exact forcingWeight_check0569
  · exact forcingWeight_check0570
  · exact forcingWeight_check0571
  · exact forcingWeight_check0572
  · exact forcingWeight_check0573
  · exact forcingWeight_check0574
  · exact forcingWeight_check0575

end NavierStokes.Nonuniqueness.Exact.November
