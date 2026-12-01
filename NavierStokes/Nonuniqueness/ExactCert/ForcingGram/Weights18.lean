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
# The weights of the rows `576` to `607` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `576` to `607`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0576` to `forcingWeightA0607`, `forcingWeightB0576` to
  `forcingWeightB0607`: the stored numerators.
* `forcingWeight_check0576` to `forcingWeight_check0607`: the rows pass the test.
* `forcingWeightAs18`, `forcingWeightBs18`, `forcingWeights_check18`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `576`. Computed during
elaboration. -/
def forcingWeightA0576 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 576)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `576`. Computed during
elaboration. -/
def forcingWeightB0576 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 576)

/-- The stored weights of the row `576` pass the kernel test. -/
theorem forcingWeight_check0576 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 576 forcingWeightA0576
      forcingWeightB0576 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `577`. Computed during
elaboration. -/
def forcingWeightA0577 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 577)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `577`. Computed during
elaboration. -/
def forcingWeightB0577 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 577)

/-- The stored weights of the row `577` pass the kernel test. -/
theorem forcingWeight_check0577 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 577 forcingWeightA0577
      forcingWeightB0577 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `578`. Computed during
elaboration. -/
def forcingWeightA0578 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 578)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `578`. Computed during
elaboration. -/
def forcingWeightB0578 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 578)

/-- The stored weights of the row `578` pass the kernel test. -/
theorem forcingWeight_check0578 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 578 forcingWeightA0578
      forcingWeightB0578 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `579`. Computed during
elaboration. -/
def forcingWeightA0579 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 579)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `579`. Computed during
elaboration. -/
def forcingWeightB0579 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 579)

/-- The stored weights of the row `579` pass the kernel test. -/
theorem forcingWeight_check0579 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 579 forcingWeightA0579
      forcingWeightB0579 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `580`. Computed during
elaboration. -/
def forcingWeightA0580 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 580)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `580`. Computed during
elaboration. -/
def forcingWeightB0580 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 580)

/-- The stored weights of the row `580` pass the kernel test. -/
theorem forcingWeight_check0580 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 580 forcingWeightA0580
      forcingWeightB0580 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `581`. Computed during
elaboration. -/
def forcingWeightA0581 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 581)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `581`. Computed during
elaboration. -/
def forcingWeightB0581 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 581)

/-- The stored weights of the row `581` pass the kernel test. -/
theorem forcingWeight_check0581 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 581 forcingWeightA0581
      forcingWeightB0581 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `582`. Computed during
elaboration. -/
def forcingWeightA0582 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 582)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `582`. Computed during
elaboration. -/
def forcingWeightB0582 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 582)

/-- The stored weights of the row `582` pass the kernel test. -/
theorem forcingWeight_check0582 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 582 forcingWeightA0582
      forcingWeightB0582 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `583`. Computed during
elaboration. -/
def forcingWeightA0583 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 583)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `583`. Computed during
elaboration. -/
def forcingWeightB0583 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 583)

/-- The stored weights of the row `583` pass the kernel test. -/
theorem forcingWeight_check0583 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 583 forcingWeightA0583
      forcingWeightB0583 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `584`. Computed during
elaboration. -/
def forcingWeightA0584 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 584)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `584`. Computed during
elaboration. -/
def forcingWeightB0584 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 584)

/-- The stored weights of the row `584` pass the kernel test. -/
theorem forcingWeight_check0584 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 584 forcingWeightA0584
      forcingWeightB0584 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `585`. Computed during
elaboration. -/
def forcingWeightA0585 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 585)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `585`. Computed during
elaboration. -/
def forcingWeightB0585 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 585)

/-- The stored weights of the row `585` pass the kernel test. -/
theorem forcingWeight_check0585 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 585 forcingWeightA0585
      forcingWeightB0585 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `586`. Computed during
elaboration. -/
def forcingWeightA0586 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 586)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `586`. Computed during
elaboration. -/
def forcingWeightB0586 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 586)

/-- The stored weights of the row `586` pass the kernel test. -/
theorem forcingWeight_check0586 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 586 forcingWeightA0586
      forcingWeightB0586 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `587`. Computed during
elaboration. -/
def forcingWeightA0587 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 587)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `587`. Computed during
elaboration. -/
def forcingWeightB0587 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 587)

/-- The stored weights of the row `587` pass the kernel test. -/
theorem forcingWeight_check0587 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 587 forcingWeightA0587
      forcingWeightB0587 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `588`. Computed during
elaboration. -/
def forcingWeightA0588 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 588)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `588`. Computed during
elaboration. -/
def forcingWeightB0588 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 588)

/-- The stored weights of the row `588` pass the kernel test. -/
theorem forcingWeight_check0588 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 588 forcingWeightA0588
      forcingWeightB0588 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `589`. Computed during
elaboration. -/
def forcingWeightA0589 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 589)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `589`. Computed during
elaboration. -/
def forcingWeightB0589 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 589)

/-- The stored weights of the row `589` pass the kernel test. -/
theorem forcingWeight_check0589 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 589 forcingWeightA0589
      forcingWeightB0589 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `590`. Computed during
elaboration. -/
def forcingWeightA0590 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 590)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `590`. Computed during
elaboration. -/
def forcingWeightB0590 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 590)

/-- The stored weights of the row `590` pass the kernel test. -/
theorem forcingWeight_check0590 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 590 forcingWeightA0590
      forcingWeightB0590 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `591`. Computed during
elaboration. -/
def forcingWeightA0591 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 591)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `591`. Computed during
elaboration. -/
def forcingWeightB0591 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 591)

/-- The stored weights of the row `591` pass the kernel test. -/
theorem forcingWeight_check0591 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 591 forcingWeightA0591
      forcingWeightB0591 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `592`. Computed during
elaboration. -/
def forcingWeightA0592 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 592)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `592`. Computed during
elaboration. -/
def forcingWeightB0592 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 592)

/-- The stored weights of the row `592` pass the kernel test. -/
theorem forcingWeight_check0592 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 592 forcingWeightA0592
      forcingWeightB0592 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `593`. Computed during
elaboration. -/
def forcingWeightA0593 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 593)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `593`. Computed during
elaboration. -/
def forcingWeightB0593 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 593)

/-- The stored weights of the row `593` pass the kernel test. -/
theorem forcingWeight_check0593 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 593 forcingWeightA0593
      forcingWeightB0593 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `594`. Computed during
elaboration. -/
def forcingWeightA0594 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 594)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `594`. Computed during
elaboration. -/
def forcingWeightB0594 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 594)

/-- The stored weights of the row `594` pass the kernel test. -/
theorem forcingWeight_check0594 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 594 forcingWeightA0594
      forcingWeightB0594 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `595`. Computed during
elaboration. -/
def forcingWeightA0595 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 595)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `595`. Computed during
elaboration. -/
def forcingWeightB0595 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 595)

/-- The stored weights of the row `595` pass the kernel test. -/
theorem forcingWeight_check0595 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 595 forcingWeightA0595
      forcingWeightB0595 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `596`. Computed during
elaboration. -/
def forcingWeightA0596 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 596)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `596`. Computed during
elaboration. -/
def forcingWeightB0596 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 596)

/-- The stored weights of the row `596` pass the kernel test. -/
theorem forcingWeight_check0596 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 596 forcingWeightA0596
      forcingWeightB0596 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `597`. Computed during
elaboration. -/
def forcingWeightA0597 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 597)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `597`. Computed during
elaboration. -/
def forcingWeightB0597 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 597)

/-- The stored weights of the row `597` pass the kernel test. -/
theorem forcingWeight_check0597 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 597 forcingWeightA0597
      forcingWeightB0597 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `598`. Computed during
elaboration. -/
def forcingWeightA0598 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 598)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `598`. Computed during
elaboration. -/
def forcingWeightB0598 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 598)

/-- The stored weights of the row `598` pass the kernel test. -/
theorem forcingWeight_check0598 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 598 forcingWeightA0598
      forcingWeightB0598 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `599`. Computed during
elaboration. -/
def forcingWeightA0599 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 599)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `599`. Computed during
elaboration. -/
def forcingWeightB0599 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 599)

/-- The stored weights of the row `599` pass the kernel test. -/
theorem forcingWeight_check0599 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 599 forcingWeightA0599
      forcingWeightB0599 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `600`. Computed during
elaboration. -/
def forcingWeightA0600 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 600)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `600`. Computed during
elaboration. -/
def forcingWeightB0600 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 600)

/-- The stored weights of the row `600` pass the kernel test. -/
theorem forcingWeight_check0600 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 600 forcingWeightA0600
      forcingWeightB0600 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `601`. Computed during
elaboration. -/
def forcingWeightA0601 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 601)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `601`. Computed during
elaboration. -/
def forcingWeightB0601 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 601)

/-- The stored weights of the row `601` pass the kernel test. -/
theorem forcingWeight_check0601 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 601 forcingWeightA0601
      forcingWeightB0601 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `602`. Computed during
elaboration. -/
def forcingWeightA0602 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 602)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `602`. Computed during
elaboration. -/
def forcingWeightB0602 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 602)

/-- The stored weights of the row `602` pass the kernel test. -/
theorem forcingWeight_check0602 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 602 forcingWeightA0602
      forcingWeightB0602 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `603`. Computed during
elaboration. -/
def forcingWeightA0603 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 603)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `603`. Computed during
elaboration. -/
def forcingWeightB0603 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 603)

/-- The stored weights of the row `603` pass the kernel test. -/
theorem forcingWeight_check0603 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 603 forcingWeightA0603
      forcingWeightB0603 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `604`. Computed during
elaboration. -/
def forcingWeightA0604 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 604)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `604`. Computed during
elaboration. -/
def forcingWeightB0604 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 604)

/-- The stored weights of the row `604` pass the kernel test. -/
theorem forcingWeight_check0604 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 604 forcingWeightA0604
      forcingWeightB0604 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `605`. Computed during
elaboration. -/
def forcingWeightA0605 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 605)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `605`. Computed during
elaboration. -/
def forcingWeightB0605 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 605)

/-- The stored weights of the row `605` pass the kernel test. -/
theorem forcingWeight_check0605 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 605 forcingWeightA0605
      forcingWeightB0605 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `606`. Computed during
elaboration. -/
def forcingWeightA0606 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 606)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `606`. Computed during
elaboration. -/
def forcingWeightB0606 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 606)

/-- The stored weights of the row `606` pass the kernel test. -/
theorem forcingWeight_check0606 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 606 forcingWeightA0606
      forcingWeightB0606 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `607`. Computed during
elaboration. -/
def forcingWeightA0607 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 607)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `607`. Computed during
elaboration. -/
def forcingWeightB0607 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 607)

/-- The stored weights of the row `607` pass the kernel test. -/
theorem forcingWeight_check0607 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 607 forcingWeightA0607
      forcingWeightB0607 = true := by
  cega

/-- The stored numerators `a` of the rows `576` to `607`. -/
def forcingWeightAs18 : List ℕ := [
  forcingWeightA0576, forcingWeightA0577, forcingWeightA0578, forcingWeightA0579,
  forcingWeightA0580, forcingWeightA0581, forcingWeightA0582, forcingWeightA0583,
  forcingWeightA0584, forcingWeightA0585, forcingWeightA0586, forcingWeightA0587,
  forcingWeightA0588, forcingWeightA0589, forcingWeightA0590, forcingWeightA0591,
  forcingWeightA0592, forcingWeightA0593, forcingWeightA0594, forcingWeightA0595,
  forcingWeightA0596, forcingWeightA0597, forcingWeightA0598, forcingWeightA0599,
  forcingWeightA0600, forcingWeightA0601, forcingWeightA0602, forcingWeightA0603,
  forcingWeightA0604, forcingWeightA0605, forcingWeightA0606, forcingWeightA0607]

/-- The stored numerators `b` of the rows `576` to `607`. -/
def forcingWeightBs18 : List ℕ := [
  forcingWeightB0576, forcingWeightB0577, forcingWeightB0578, forcingWeightB0579,
  forcingWeightB0580, forcingWeightB0581, forcingWeightB0582, forcingWeightB0583,
  forcingWeightB0584, forcingWeightB0585, forcingWeightB0586, forcingWeightB0587,
  forcingWeightB0588, forcingWeightB0589, forcingWeightB0590, forcingWeightB0591,
  forcingWeightB0592, forcingWeightB0593, forcingWeightB0594, forcingWeightB0595,
  forcingWeightB0596, forcingWeightB0597, forcingWeightB0598, forcingWeightB0599,
  forcingWeightB0600, forcingWeightB0601, forcingWeightB0602, forcingWeightB0603,
  forcingWeightB0604, forcingWeightB0605, forcingWeightB0606, forcingWeightB0607]

/-- The rows `576` to `607` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check18 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (576 + r)
      (forcingWeightAs18.getD r 0) (forcingWeightBs18.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0576
  · exact forcingWeight_check0577
  · exact forcingWeight_check0578
  · exact forcingWeight_check0579
  · exact forcingWeight_check0580
  · exact forcingWeight_check0581
  · exact forcingWeight_check0582
  · exact forcingWeight_check0583
  · exact forcingWeight_check0584
  · exact forcingWeight_check0585
  · exact forcingWeight_check0586
  · exact forcingWeight_check0587
  · exact forcingWeight_check0588
  · exact forcingWeight_check0589
  · exact forcingWeight_check0590
  · exact forcingWeight_check0591
  · exact forcingWeight_check0592
  · exact forcingWeight_check0593
  · exact forcingWeight_check0594
  · exact forcingWeight_check0595
  · exact forcingWeight_check0596
  · exact forcingWeight_check0597
  · exact forcingWeight_check0598
  · exact forcingWeight_check0599
  · exact forcingWeight_check0600
  · exact forcingWeight_check0601
  · exact forcingWeight_check0602
  · exact forcingWeight_check0603
  · exact forcingWeight_check0604
  · exact forcingWeight_check0605
  · exact forcingWeight_check0606
  · exact forcingWeight_check0607

end NavierStokes.Nonuniqueness.Exact.November
