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
# The weights of the rows `608` to `639` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `608` to `639`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0608` to `forcingWeightA0639`, `forcingWeightB0608` to
  `forcingWeightB0639`: the stored numerators.
* `forcingWeight_check0608` to `forcingWeight_check0639`: the rows pass the test.
* `forcingWeightAs19`, `forcingWeightBs19`, `forcingWeights_check19`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `608`. Computed during
elaboration. -/
def forcingWeightA0608 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 608)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `608`. Computed during
elaboration. -/
def forcingWeightB0608 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 608)

/-- The stored weights of the row `608` pass the kernel test. -/
theorem forcingWeight_check0608 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 608 forcingWeightA0608
      forcingWeightB0608 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `609`. Computed during
elaboration. -/
def forcingWeightA0609 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 609)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `609`. Computed during
elaboration. -/
def forcingWeightB0609 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 609)

/-- The stored weights of the row `609` pass the kernel test. -/
theorem forcingWeight_check0609 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 609 forcingWeightA0609
      forcingWeightB0609 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `610`. Computed during
elaboration. -/
def forcingWeightA0610 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 610)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `610`. Computed during
elaboration. -/
def forcingWeightB0610 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 610)

/-- The stored weights of the row `610` pass the kernel test. -/
theorem forcingWeight_check0610 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 610 forcingWeightA0610
      forcingWeightB0610 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `611`. Computed during
elaboration. -/
def forcingWeightA0611 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 611)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `611`. Computed during
elaboration. -/
def forcingWeightB0611 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 611)

/-- The stored weights of the row `611` pass the kernel test. -/
theorem forcingWeight_check0611 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 611 forcingWeightA0611
      forcingWeightB0611 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `612`. Computed during
elaboration. -/
def forcingWeightA0612 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 612)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `612`. Computed during
elaboration. -/
def forcingWeightB0612 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 612)

/-- The stored weights of the row `612` pass the kernel test. -/
theorem forcingWeight_check0612 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 612 forcingWeightA0612
      forcingWeightB0612 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `613`. Computed during
elaboration. -/
def forcingWeightA0613 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 613)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `613`. Computed during
elaboration. -/
def forcingWeightB0613 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 613)

/-- The stored weights of the row `613` pass the kernel test. -/
theorem forcingWeight_check0613 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 613 forcingWeightA0613
      forcingWeightB0613 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `614`. Computed during
elaboration. -/
def forcingWeightA0614 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 614)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `614`. Computed during
elaboration. -/
def forcingWeightB0614 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 614)

/-- The stored weights of the row `614` pass the kernel test. -/
theorem forcingWeight_check0614 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 614 forcingWeightA0614
      forcingWeightB0614 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `615`. Computed during
elaboration. -/
def forcingWeightA0615 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 615)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `615`. Computed during
elaboration. -/
def forcingWeightB0615 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 615)

/-- The stored weights of the row `615` pass the kernel test. -/
theorem forcingWeight_check0615 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 615 forcingWeightA0615
      forcingWeightB0615 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `616`. Computed during
elaboration. -/
def forcingWeightA0616 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 616)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `616`. Computed during
elaboration. -/
def forcingWeightB0616 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 616)

/-- The stored weights of the row `616` pass the kernel test. -/
theorem forcingWeight_check0616 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 616 forcingWeightA0616
      forcingWeightB0616 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `617`. Computed during
elaboration. -/
def forcingWeightA0617 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 617)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `617`. Computed during
elaboration. -/
def forcingWeightB0617 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 617)

/-- The stored weights of the row `617` pass the kernel test. -/
theorem forcingWeight_check0617 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 617 forcingWeightA0617
      forcingWeightB0617 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `618`. Computed during
elaboration. -/
def forcingWeightA0618 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 618)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `618`. Computed during
elaboration. -/
def forcingWeightB0618 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 618)

/-- The stored weights of the row `618` pass the kernel test. -/
theorem forcingWeight_check0618 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 618 forcingWeightA0618
      forcingWeightB0618 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `619`. Computed during
elaboration. -/
def forcingWeightA0619 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 619)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `619`. Computed during
elaboration. -/
def forcingWeightB0619 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 619)

/-- The stored weights of the row `619` pass the kernel test. -/
theorem forcingWeight_check0619 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 619 forcingWeightA0619
      forcingWeightB0619 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `620`. Computed during
elaboration. -/
def forcingWeightA0620 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 620)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `620`. Computed during
elaboration. -/
def forcingWeightB0620 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 620)

/-- The stored weights of the row `620` pass the kernel test. -/
theorem forcingWeight_check0620 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 620 forcingWeightA0620
      forcingWeightB0620 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `621`. Computed during
elaboration. -/
def forcingWeightA0621 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 621)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `621`. Computed during
elaboration. -/
def forcingWeightB0621 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 621)

/-- The stored weights of the row `621` pass the kernel test. -/
theorem forcingWeight_check0621 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 621 forcingWeightA0621
      forcingWeightB0621 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `622`. Computed during
elaboration. -/
def forcingWeightA0622 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 622)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `622`. Computed during
elaboration. -/
def forcingWeightB0622 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 622)

/-- The stored weights of the row `622` pass the kernel test. -/
theorem forcingWeight_check0622 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 622 forcingWeightA0622
      forcingWeightB0622 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `623`. Computed during
elaboration. -/
def forcingWeightA0623 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 623)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `623`. Computed during
elaboration. -/
def forcingWeightB0623 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 623)

/-- The stored weights of the row `623` pass the kernel test. -/
theorem forcingWeight_check0623 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 623 forcingWeightA0623
      forcingWeightB0623 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `624`. Computed during
elaboration. -/
def forcingWeightA0624 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 624)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `624`. Computed during
elaboration. -/
def forcingWeightB0624 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 624)

/-- The stored weights of the row `624` pass the kernel test. -/
theorem forcingWeight_check0624 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 624 forcingWeightA0624
      forcingWeightB0624 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `625`. Computed during
elaboration. -/
def forcingWeightA0625 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 625)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `625`. Computed during
elaboration. -/
def forcingWeightB0625 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 625)

/-- The stored weights of the row `625` pass the kernel test. -/
theorem forcingWeight_check0625 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 625 forcingWeightA0625
      forcingWeightB0625 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `626`. Computed during
elaboration. -/
def forcingWeightA0626 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 626)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `626`. Computed during
elaboration. -/
def forcingWeightB0626 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 626)

/-- The stored weights of the row `626` pass the kernel test. -/
theorem forcingWeight_check0626 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 626 forcingWeightA0626
      forcingWeightB0626 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `627`. Computed during
elaboration. -/
def forcingWeightA0627 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 627)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `627`. Computed during
elaboration. -/
def forcingWeightB0627 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 627)

/-- The stored weights of the row `627` pass the kernel test. -/
theorem forcingWeight_check0627 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 627 forcingWeightA0627
      forcingWeightB0627 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `628`. Computed during
elaboration. -/
def forcingWeightA0628 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 628)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `628`. Computed during
elaboration. -/
def forcingWeightB0628 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 628)

/-- The stored weights of the row `628` pass the kernel test. -/
theorem forcingWeight_check0628 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 628 forcingWeightA0628
      forcingWeightB0628 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `629`. Computed during
elaboration. -/
def forcingWeightA0629 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 629)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `629`. Computed during
elaboration. -/
def forcingWeightB0629 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 629)

/-- The stored weights of the row `629` pass the kernel test. -/
theorem forcingWeight_check0629 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 629 forcingWeightA0629
      forcingWeightB0629 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `630`. Computed during
elaboration. -/
def forcingWeightA0630 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 630)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `630`. Computed during
elaboration. -/
def forcingWeightB0630 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 630)

/-- The stored weights of the row `630` pass the kernel test. -/
theorem forcingWeight_check0630 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 630 forcingWeightA0630
      forcingWeightB0630 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `631`. Computed during
elaboration. -/
def forcingWeightA0631 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 631)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `631`. Computed during
elaboration. -/
def forcingWeightB0631 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 631)

/-- The stored weights of the row `631` pass the kernel test. -/
theorem forcingWeight_check0631 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 631 forcingWeightA0631
      forcingWeightB0631 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `632`. Computed during
elaboration. -/
def forcingWeightA0632 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 632)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `632`. Computed during
elaboration. -/
def forcingWeightB0632 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 632)

/-- The stored weights of the row `632` pass the kernel test. -/
theorem forcingWeight_check0632 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 632 forcingWeightA0632
      forcingWeightB0632 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `633`. Computed during
elaboration. -/
def forcingWeightA0633 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 633)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `633`. Computed during
elaboration. -/
def forcingWeightB0633 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 633)

/-- The stored weights of the row `633` pass the kernel test. -/
theorem forcingWeight_check0633 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 633 forcingWeightA0633
      forcingWeightB0633 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `634`. Computed during
elaboration. -/
def forcingWeightA0634 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 634)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `634`. Computed during
elaboration. -/
def forcingWeightB0634 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 634)

/-- The stored weights of the row `634` pass the kernel test. -/
theorem forcingWeight_check0634 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 634 forcingWeightA0634
      forcingWeightB0634 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `635`. Computed during
elaboration. -/
def forcingWeightA0635 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 635)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `635`. Computed during
elaboration. -/
def forcingWeightB0635 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 635)

/-- The stored weights of the row `635` pass the kernel test. -/
theorem forcingWeight_check0635 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 635 forcingWeightA0635
      forcingWeightB0635 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `636`. Computed during
elaboration. -/
def forcingWeightA0636 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 636)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `636`. Computed during
elaboration. -/
def forcingWeightB0636 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 636)

/-- The stored weights of the row `636` pass the kernel test. -/
theorem forcingWeight_check0636 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 636 forcingWeightA0636
      forcingWeightB0636 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `637`. Computed during
elaboration. -/
def forcingWeightA0637 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 637)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `637`. Computed during
elaboration. -/
def forcingWeightB0637 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 637)

/-- The stored weights of the row `637` pass the kernel test. -/
theorem forcingWeight_check0637 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 637 forcingWeightA0637
      forcingWeightB0637 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `638`. Computed during
elaboration. -/
def forcingWeightA0638 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 638)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `638`. Computed during
elaboration. -/
def forcingWeightB0638 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 638)

/-- The stored weights of the row `638` pass the kernel test. -/
theorem forcingWeight_check0638 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 638 forcingWeightA0638
      forcingWeightB0638 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `639`. Computed during
elaboration. -/
def forcingWeightA0639 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 639)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `639`. Computed during
elaboration. -/
def forcingWeightB0639 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 639)

/-- The stored weights of the row `639` pass the kernel test. -/
theorem forcingWeight_check0639 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 639 forcingWeightA0639
      forcingWeightB0639 = true := by
  cega

/-- The stored numerators `a` of the rows `608` to `639`. -/
def forcingWeightAs19 : List ℕ := [
  forcingWeightA0608, forcingWeightA0609, forcingWeightA0610, forcingWeightA0611,
  forcingWeightA0612, forcingWeightA0613, forcingWeightA0614, forcingWeightA0615,
  forcingWeightA0616, forcingWeightA0617, forcingWeightA0618, forcingWeightA0619,
  forcingWeightA0620, forcingWeightA0621, forcingWeightA0622, forcingWeightA0623,
  forcingWeightA0624, forcingWeightA0625, forcingWeightA0626, forcingWeightA0627,
  forcingWeightA0628, forcingWeightA0629, forcingWeightA0630, forcingWeightA0631,
  forcingWeightA0632, forcingWeightA0633, forcingWeightA0634, forcingWeightA0635,
  forcingWeightA0636, forcingWeightA0637, forcingWeightA0638, forcingWeightA0639]

/-- The stored numerators `b` of the rows `608` to `639`. -/
def forcingWeightBs19 : List ℕ := [
  forcingWeightB0608, forcingWeightB0609, forcingWeightB0610, forcingWeightB0611,
  forcingWeightB0612, forcingWeightB0613, forcingWeightB0614, forcingWeightB0615,
  forcingWeightB0616, forcingWeightB0617, forcingWeightB0618, forcingWeightB0619,
  forcingWeightB0620, forcingWeightB0621, forcingWeightB0622, forcingWeightB0623,
  forcingWeightB0624, forcingWeightB0625, forcingWeightB0626, forcingWeightB0627,
  forcingWeightB0628, forcingWeightB0629, forcingWeightB0630, forcingWeightB0631,
  forcingWeightB0632, forcingWeightB0633, forcingWeightB0634, forcingWeightB0635,
  forcingWeightB0636, forcingWeightB0637, forcingWeightB0638, forcingWeightB0639]

/-- The rows `608` to `639` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check19 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (608 + r)
      (forcingWeightAs19.getD r 0) (forcingWeightBs19.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0608
  · exact forcingWeight_check0609
  · exact forcingWeight_check0610
  · exact forcingWeight_check0611
  · exact forcingWeight_check0612
  · exact forcingWeight_check0613
  · exact forcingWeight_check0614
  · exact forcingWeight_check0615
  · exact forcingWeight_check0616
  · exact forcingWeight_check0617
  · exact forcingWeight_check0618
  · exact forcingWeight_check0619
  · exact forcingWeight_check0620
  · exact forcingWeight_check0621
  · exact forcingWeight_check0622
  · exact forcingWeight_check0623
  · exact forcingWeight_check0624
  · exact forcingWeight_check0625
  · exact forcingWeight_check0626
  · exact forcingWeight_check0627
  · exact forcingWeight_check0628
  · exact forcingWeight_check0629
  · exact forcingWeight_check0630
  · exact forcingWeight_check0631
  · exact forcingWeight_check0632
  · exact forcingWeight_check0633
  · exact forcingWeight_check0634
  · exact forcingWeight_check0635
  · exact forcingWeight_check0636
  · exact forcingWeight_check0637
  · exact forcingWeight_check0638
  · exact forcingWeight_check0639

end NavierStokes.Nonuniqueness.Exact.November
