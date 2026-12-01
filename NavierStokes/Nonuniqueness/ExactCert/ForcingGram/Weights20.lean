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
# The weights of the rows `640` to `671` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `640` to `671`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0640` to `forcingWeightA0671`, `forcingWeightB0640` to
  `forcingWeightB0671`: the stored numerators.
* `forcingWeight_check0640` to `forcingWeight_check0671`: the rows pass the test.
* `forcingWeightAs20`, `forcingWeightBs20`, `forcingWeights_check20`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `640`. Computed during
elaboration. -/
def forcingWeightA0640 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 640)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `640`. Computed during
elaboration. -/
def forcingWeightB0640 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 640)

/-- The stored weights of the row `640` pass the kernel test. -/
theorem forcingWeight_check0640 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 640 forcingWeightA0640
      forcingWeightB0640 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `641`. Computed during
elaboration. -/
def forcingWeightA0641 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 641)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `641`. Computed during
elaboration. -/
def forcingWeightB0641 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 641)

/-- The stored weights of the row `641` pass the kernel test. -/
theorem forcingWeight_check0641 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 641 forcingWeightA0641
      forcingWeightB0641 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `642`. Computed during
elaboration. -/
def forcingWeightA0642 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 642)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `642`. Computed during
elaboration. -/
def forcingWeightB0642 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 642)

/-- The stored weights of the row `642` pass the kernel test. -/
theorem forcingWeight_check0642 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 642 forcingWeightA0642
      forcingWeightB0642 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `643`. Computed during
elaboration. -/
def forcingWeightA0643 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 643)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `643`. Computed during
elaboration. -/
def forcingWeightB0643 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 643)

/-- The stored weights of the row `643` pass the kernel test. -/
theorem forcingWeight_check0643 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 643 forcingWeightA0643
      forcingWeightB0643 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `644`. Computed during
elaboration. -/
def forcingWeightA0644 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 644)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `644`. Computed during
elaboration. -/
def forcingWeightB0644 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 644)

/-- The stored weights of the row `644` pass the kernel test. -/
theorem forcingWeight_check0644 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 644 forcingWeightA0644
      forcingWeightB0644 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `645`. Computed during
elaboration. -/
def forcingWeightA0645 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 645)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `645`. Computed during
elaboration. -/
def forcingWeightB0645 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 645)

/-- The stored weights of the row `645` pass the kernel test. -/
theorem forcingWeight_check0645 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 645 forcingWeightA0645
      forcingWeightB0645 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `646`. Computed during
elaboration. -/
def forcingWeightA0646 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 646)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `646`. Computed during
elaboration. -/
def forcingWeightB0646 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 646)

/-- The stored weights of the row `646` pass the kernel test. -/
theorem forcingWeight_check0646 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 646 forcingWeightA0646
      forcingWeightB0646 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `647`. Computed during
elaboration. -/
def forcingWeightA0647 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 647)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `647`. Computed during
elaboration. -/
def forcingWeightB0647 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 647)

/-- The stored weights of the row `647` pass the kernel test. -/
theorem forcingWeight_check0647 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 647 forcingWeightA0647
      forcingWeightB0647 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `648`. Computed during
elaboration. -/
def forcingWeightA0648 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 648)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `648`. Computed during
elaboration. -/
def forcingWeightB0648 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 648)

/-- The stored weights of the row `648` pass the kernel test. -/
theorem forcingWeight_check0648 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 648 forcingWeightA0648
      forcingWeightB0648 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `649`. Computed during
elaboration. -/
def forcingWeightA0649 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 649)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `649`. Computed during
elaboration. -/
def forcingWeightB0649 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 649)

/-- The stored weights of the row `649` pass the kernel test. -/
theorem forcingWeight_check0649 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 649 forcingWeightA0649
      forcingWeightB0649 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `650`. Computed during
elaboration. -/
def forcingWeightA0650 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 650)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `650`. Computed during
elaboration. -/
def forcingWeightB0650 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 650)

/-- The stored weights of the row `650` pass the kernel test. -/
theorem forcingWeight_check0650 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 650 forcingWeightA0650
      forcingWeightB0650 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `651`. Computed during
elaboration. -/
def forcingWeightA0651 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 651)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `651`. Computed during
elaboration. -/
def forcingWeightB0651 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 651)

/-- The stored weights of the row `651` pass the kernel test. -/
theorem forcingWeight_check0651 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 651 forcingWeightA0651
      forcingWeightB0651 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `652`. Computed during
elaboration. -/
def forcingWeightA0652 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 652)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `652`. Computed during
elaboration. -/
def forcingWeightB0652 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 652)

/-- The stored weights of the row `652` pass the kernel test. -/
theorem forcingWeight_check0652 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 652 forcingWeightA0652
      forcingWeightB0652 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `653`. Computed during
elaboration. -/
def forcingWeightA0653 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 653)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `653`. Computed during
elaboration. -/
def forcingWeightB0653 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 653)

/-- The stored weights of the row `653` pass the kernel test. -/
theorem forcingWeight_check0653 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 653 forcingWeightA0653
      forcingWeightB0653 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `654`. Computed during
elaboration. -/
def forcingWeightA0654 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 654)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `654`. Computed during
elaboration. -/
def forcingWeightB0654 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 654)

/-- The stored weights of the row `654` pass the kernel test. -/
theorem forcingWeight_check0654 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 654 forcingWeightA0654
      forcingWeightB0654 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `655`. Computed during
elaboration. -/
def forcingWeightA0655 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 655)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `655`. Computed during
elaboration. -/
def forcingWeightB0655 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 655)

/-- The stored weights of the row `655` pass the kernel test. -/
theorem forcingWeight_check0655 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 655 forcingWeightA0655
      forcingWeightB0655 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `656`. Computed during
elaboration. -/
def forcingWeightA0656 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 656)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `656`. Computed during
elaboration. -/
def forcingWeightB0656 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 656)

/-- The stored weights of the row `656` pass the kernel test. -/
theorem forcingWeight_check0656 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 656 forcingWeightA0656
      forcingWeightB0656 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `657`. Computed during
elaboration. -/
def forcingWeightA0657 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 657)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `657`. Computed during
elaboration. -/
def forcingWeightB0657 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 657)

/-- The stored weights of the row `657` pass the kernel test. -/
theorem forcingWeight_check0657 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 657 forcingWeightA0657
      forcingWeightB0657 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `658`. Computed during
elaboration. -/
def forcingWeightA0658 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 658)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `658`. Computed during
elaboration. -/
def forcingWeightB0658 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 658)

/-- The stored weights of the row `658` pass the kernel test. -/
theorem forcingWeight_check0658 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 658 forcingWeightA0658
      forcingWeightB0658 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `659`. Computed during
elaboration. -/
def forcingWeightA0659 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 659)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `659`. Computed during
elaboration. -/
def forcingWeightB0659 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 659)

/-- The stored weights of the row `659` pass the kernel test. -/
theorem forcingWeight_check0659 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 659 forcingWeightA0659
      forcingWeightB0659 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `660`. Computed during
elaboration. -/
def forcingWeightA0660 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 660)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `660`. Computed during
elaboration. -/
def forcingWeightB0660 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 660)

/-- The stored weights of the row `660` pass the kernel test. -/
theorem forcingWeight_check0660 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 660 forcingWeightA0660
      forcingWeightB0660 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `661`. Computed during
elaboration. -/
def forcingWeightA0661 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 661)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `661`. Computed during
elaboration. -/
def forcingWeightB0661 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 661)

/-- The stored weights of the row `661` pass the kernel test. -/
theorem forcingWeight_check0661 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 661 forcingWeightA0661
      forcingWeightB0661 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `662`. Computed during
elaboration. -/
def forcingWeightA0662 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 662)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `662`. Computed during
elaboration. -/
def forcingWeightB0662 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 662)

/-- The stored weights of the row `662` pass the kernel test. -/
theorem forcingWeight_check0662 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 662 forcingWeightA0662
      forcingWeightB0662 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `663`. Computed during
elaboration. -/
def forcingWeightA0663 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 663)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `663`. Computed during
elaboration. -/
def forcingWeightB0663 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 663)

/-- The stored weights of the row `663` pass the kernel test. -/
theorem forcingWeight_check0663 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 663 forcingWeightA0663
      forcingWeightB0663 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `664`. Computed during
elaboration. -/
def forcingWeightA0664 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 664)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `664`. Computed during
elaboration. -/
def forcingWeightB0664 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 664)

/-- The stored weights of the row `664` pass the kernel test. -/
theorem forcingWeight_check0664 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 664 forcingWeightA0664
      forcingWeightB0664 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `665`. Computed during
elaboration. -/
def forcingWeightA0665 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 665)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `665`. Computed during
elaboration. -/
def forcingWeightB0665 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 665)

/-- The stored weights of the row `665` pass the kernel test. -/
theorem forcingWeight_check0665 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 665 forcingWeightA0665
      forcingWeightB0665 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `666`. Computed during
elaboration. -/
def forcingWeightA0666 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 666)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `666`. Computed during
elaboration. -/
def forcingWeightB0666 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 666)

/-- The stored weights of the row `666` pass the kernel test. -/
theorem forcingWeight_check0666 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 666 forcingWeightA0666
      forcingWeightB0666 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `667`. Computed during
elaboration. -/
def forcingWeightA0667 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 667)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `667`. Computed during
elaboration. -/
def forcingWeightB0667 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 667)

/-- The stored weights of the row `667` pass the kernel test. -/
theorem forcingWeight_check0667 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 667 forcingWeightA0667
      forcingWeightB0667 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `668`. Computed during
elaboration. -/
def forcingWeightA0668 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 668)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `668`. Computed during
elaboration. -/
def forcingWeightB0668 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 668)

/-- The stored weights of the row `668` pass the kernel test. -/
theorem forcingWeight_check0668 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 668 forcingWeightA0668
      forcingWeightB0668 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `669`. Computed during
elaboration. -/
def forcingWeightA0669 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 669)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `669`. Computed during
elaboration. -/
def forcingWeightB0669 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 669)

/-- The stored weights of the row `669` pass the kernel test. -/
theorem forcingWeight_check0669 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 669 forcingWeightA0669
      forcingWeightB0669 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `670`. Computed during
elaboration. -/
def forcingWeightA0670 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 670)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `670`. Computed during
elaboration. -/
def forcingWeightB0670 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 670)

/-- The stored weights of the row `670` pass the kernel test. -/
theorem forcingWeight_check0670 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 670 forcingWeightA0670
      forcingWeightB0670 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `671`. Computed during
elaboration. -/
def forcingWeightA0671 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 671)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `671`. Computed during
elaboration. -/
def forcingWeightB0671 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 671)

/-- The stored weights of the row `671` pass the kernel test. -/
theorem forcingWeight_check0671 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 671 forcingWeightA0671
      forcingWeightB0671 = true := by
  cega

/-- The stored numerators `a` of the rows `640` to `671`. -/
def forcingWeightAs20 : List ℕ := [
  forcingWeightA0640, forcingWeightA0641, forcingWeightA0642, forcingWeightA0643,
  forcingWeightA0644, forcingWeightA0645, forcingWeightA0646, forcingWeightA0647,
  forcingWeightA0648, forcingWeightA0649, forcingWeightA0650, forcingWeightA0651,
  forcingWeightA0652, forcingWeightA0653, forcingWeightA0654, forcingWeightA0655,
  forcingWeightA0656, forcingWeightA0657, forcingWeightA0658, forcingWeightA0659,
  forcingWeightA0660, forcingWeightA0661, forcingWeightA0662, forcingWeightA0663,
  forcingWeightA0664, forcingWeightA0665, forcingWeightA0666, forcingWeightA0667,
  forcingWeightA0668, forcingWeightA0669, forcingWeightA0670, forcingWeightA0671]

/-- The stored numerators `b` of the rows `640` to `671`. -/
def forcingWeightBs20 : List ℕ := [
  forcingWeightB0640, forcingWeightB0641, forcingWeightB0642, forcingWeightB0643,
  forcingWeightB0644, forcingWeightB0645, forcingWeightB0646, forcingWeightB0647,
  forcingWeightB0648, forcingWeightB0649, forcingWeightB0650, forcingWeightB0651,
  forcingWeightB0652, forcingWeightB0653, forcingWeightB0654, forcingWeightB0655,
  forcingWeightB0656, forcingWeightB0657, forcingWeightB0658, forcingWeightB0659,
  forcingWeightB0660, forcingWeightB0661, forcingWeightB0662, forcingWeightB0663,
  forcingWeightB0664, forcingWeightB0665, forcingWeightB0666, forcingWeightB0667,
  forcingWeightB0668, forcingWeightB0669, forcingWeightB0670, forcingWeightB0671]

/-- The rows `640` to `671` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check20 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (640 + r)
      (forcingWeightAs20.getD r 0) (forcingWeightBs20.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0640
  · exact forcingWeight_check0641
  · exact forcingWeight_check0642
  · exact forcingWeight_check0643
  · exact forcingWeight_check0644
  · exact forcingWeight_check0645
  · exact forcingWeight_check0646
  · exact forcingWeight_check0647
  · exact forcingWeight_check0648
  · exact forcingWeight_check0649
  · exact forcingWeight_check0650
  · exact forcingWeight_check0651
  · exact forcingWeight_check0652
  · exact forcingWeight_check0653
  · exact forcingWeight_check0654
  · exact forcingWeight_check0655
  · exact forcingWeight_check0656
  · exact forcingWeight_check0657
  · exact forcingWeight_check0658
  · exact forcingWeight_check0659
  · exact forcingWeight_check0660
  · exact forcingWeight_check0661
  · exact forcingWeight_check0662
  · exact forcingWeight_check0663
  · exact forcingWeight_check0664
  · exact forcingWeight_check0665
  · exact forcingWeight_check0666
  · exact forcingWeight_check0667
  · exact forcingWeight_check0668
  · exact forcingWeight_check0669
  · exact forcingWeight_check0670
  · exact forcingWeight_check0671

end NavierStokes.Nonuniqueness.Exact.November
