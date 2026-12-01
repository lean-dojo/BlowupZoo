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
# The weights of the rows `768` to `799` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `768` to `799`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0768` to `forcingWeightA0799`, `forcingWeightB0768` to
  `forcingWeightB0799`: the stored numerators.
* `forcingWeight_check0768` to `forcingWeight_check0799`: the rows pass the test.
* `forcingWeightAs24`, `forcingWeightBs24`, `forcingWeights_check24`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `768`. Computed during
elaboration. -/
def forcingWeightA0768 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 768)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `768`. Computed during
elaboration. -/
def forcingWeightB0768 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 768)

/-- The stored weights of the row `768` pass the kernel test. -/
theorem forcingWeight_check0768 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 768 forcingWeightA0768
      forcingWeightB0768 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `769`. Computed during
elaboration. -/
def forcingWeightA0769 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 769)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `769`. Computed during
elaboration. -/
def forcingWeightB0769 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 769)

/-- The stored weights of the row `769` pass the kernel test. -/
theorem forcingWeight_check0769 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 769 forcingWeightA0769
      forcingWeightB0769 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `770`. Computed during
elaboration. -/
def forcingWeightA0770 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 770)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `770`. Computed during
elaboration. -/
def forcingWeightB0770 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 770)

/-- The stored weights of the row `770` pass the kernel test. -/
theorem forcingWeight_check0770 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 770 forcingWeightA0770
      forcingWeightB0770 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `771`. Computed during
elaboration. -/
def forcingWeightA0771 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 771)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `771`. Computed during
elaboration. -/
def forcingWeightB0771 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 771)

/-- The stored weights of the row `771` pass the kernel test. -/
theorem forcingWeight_check0771 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 771 forcingWeightA0771
      forcingWeightB0771 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `772`. Computed during
elaboration. -/
def forcingWeightA0772 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 772)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `772`. Computed during
elaboration. -/
def forcingWeightB0772 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 772)

/-- The stored weights of the row `772` pass the kernel test. -/
theorem forcingWeight_check0772 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 772 forcingWeightA0772
      forcingWeightB0772 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `773`. Computed during
elaboration. -/
def forcingWeightA0773 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 773)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `773`. Computed during
elaboration. -/
def forcingWeightB0773 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 773)

/-- The stored weights of the row `773` pass the kernel test. -/
theorem forcingWeight_check0773 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 773 forcingWeightA0773
      forcingWeightB0773 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `774`. Computed during
elaboration. -/
def forcingWeightA0774 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 774)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `774`. Computed during
elaboration. -/
def forcingWeightB0774 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 774)

/-- The stored weights of the row `774` pass the kernel test. -/
theorem forcingWeight_check0774 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 774 forcingWeightA0774
      forcingWeightB0774 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `775`. Computed during
elaboration. -/
def forcingWeightA0775 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 775)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `775`. Computed during
elaboration. -/
def forcingWeightB0775 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 775)

/-- The stored weights of the row `775` pass the kernel test. -/
theorem forcingWeight_check0775 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 775 forcingWeightA0775
      forcingWeightB0775 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `776`. Computed during
elaboration. -/
def forcingWeightA0776 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 776)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `776`. Computed during
elaboration. -/
def forcingWeightB0776 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 776)

/-- The stored weights of the row `776` pass the kernel test. -/
theorem forcingWeight_check0776 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 776 forcingWeightA0776
      forcingWeightB0776 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `777`. Computed during
elaboration. -/
def forcingWeightA0777 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 777)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `777`. Computed during
elaboration. -/
def forcingWeightB0777 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 777)

/-- The stored weights of the row `777` pass the kernel test. -/
theorem forcingWeight_check0777 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 777 forcingWeightA0777
      forcingWeightB0777 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `778`. Computed during
elaboration. -/
def forcingWeightA0778 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 778)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `778`. Computed during
elaboration. -/
def forcingWeightB0778 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 778)

/-- The stored weights of the row `778` pass the kernel test. -/
theorem forcingWeight_check0778 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 778 forcingWeightA0778
      forcingWeightB0778 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `779`. Computed during
elaboration. -/
def forcingWeightA0779 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 779)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `779`. Computed during
elaboration. -/
def forcingWeightB0779 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 779)

/-- The stored weights of the row `779` pass the kernel test. -/
theorem forcingWeight_check0779 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 779 forcingWeightA0779
      forcingWeightB0779 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `780`. Computed during
elaboration. -/
def forcingWeightA0780 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 780)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `780`. Computed during
elaboration. -/
def forcingWeightB0780 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 780)

/-- The stored weights of the row `780` pass the kernel test. -/
theorem forcingWeight_check0780 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 780 forcingWeightA0780
      forcingWeightB0780 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `781`. Computed during
elaboration. -/
def forcingWeightA0781 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 781)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `781`. Computed during
elaboration. -/
def forcingWeightB0781 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 781)

/-- The stored weights of the row `781` pass the kernel test. -/
theorem forcingWeight_check0781 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 781 forcingWeightA0781
      forcingWeightB0781 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `782`. Computed during
elaboration. -/
def forcingWeightA0782 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 782)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `782`. Computed during
elaboration. -/
def forcingWeightB0782 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 782)

/-- The stored weights of the row `782` pass the kernel test. -/
theorem forcingWeight_check0782 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 782 forcingWeightA0782
      forcingWeightB0782 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `783`. Computed during
elaboration. -/
def forcingWeightA0783 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 783)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `783`. Computed during
elaboration. -/
def forcingWeightB0783 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 783)

/-- The stored weights of the row `783` pass the kernel test. -/
theorem forcingWeight_check0783 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 783 forcingWeightA0783
      forcingWeightB0783 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `784`. Computed during
elaboration. -/
def forcingWeightA0784 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 784)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `784`. Computed during
elaboration. -/
def forcingWeightB0784 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 784)

/-- The stored weights of the row `784` pass the kernel test. -/
theorem forcingWeight_check0784 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 784 forcingWeightA0784
      forcingWeightB0784 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `785`. Computed during
elaboration. -/
def forcingWeightA0785 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 785)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `785`. Computed during
elaboration. -/
def forcingWeightB0785 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 785)

/-- The stored weights of the row `785` pass the kernel test. -/
theorem forcingWeight_check0785 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 785 forcingWeightA0785
      forcingWeightB0785 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `786`. Computed during
elaboration. -/
def forcingWeightA0786 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 786)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `786`. Computed during
elaboration. -/
def forcingWeightB0786 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 786)

/-- The stored weights of the row `786` pass the kernel test. -/
theorem forcingWeight_check0786 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 786 forcingWeightA0786
      forcingWeightB0786 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `787`. Computed during
elaboration. -/
def forcingWeightA0787 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 787)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `787`. Computed during
elaboration. -/
def forcingWeightB0787 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 787)

/-- The stored weights of the row `787` pass the kernel test. -/
theorem forcingWeight_check0787 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 787 forcingWeightA0787
      forcingWeightB0787 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `788`. Computed during
elaboration. -/
def forcingWeightA0788 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 788)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `788`. Computed during
elaboration. -/
def forcingWeightB0788 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 788)

/-- The stored weights of the row `788` pass the kernel test. -/
theorem forcingWeight_check0788 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 788 forcingWeightA0788
      forcingWeightB0788 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `789`. Computed during
elaboration. -/
def forcingWeightA0789 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 789)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `789`. Computed during
elaboration. -/
def forcingWeightB0789 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 789)

/-- The stored weights of the row `789` pass the kernel test. -/
theorem forcingWeight_check0789 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 789 forcingWeightA0789
      forcingWeightB0789 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `790`. Computed during
elaboration. -/
def forcingWeightA0790 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 790)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `790`. Computed during
elaboration. -/
def forcingWeightB0790 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 790)

/-- The stored weights of the row `790` pass the kernel test. -/
theorem forcingWeight_check0790 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 790 forcingWeightA0790
      forcingWeightB0790 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `791`. Computed during
elaboration. -/
def forcingWeightA0791 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 791)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `791`. Computed during
elaboration. -/
def forcingWeightB0791 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 791)

/-- The stored weights of the row `791` pass the kernel test. -/
theorem forcingWeight_check0791 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 791 forcingWeightA0791
      forcingWeightB0791 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `792`. Computed during
elaboration. -/
def forcingWeightA0792 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 792)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `792`. Computed during
elaboration. -/
def forcingWeightB0792 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 792)

/-- The stored weights of the row `792` pass the kernel test. -/
theorem forcingWeight_check0792 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 792 forcingWeightA0792
      forcingWeightB0792 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `793`. Computed during
elaboration. -/
def forcingWeightA0793 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 793)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `793`. Computed during
elaboration. -/
def forcingWeightB0793 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 793)

/-- The stored weights of the row `793` pass the kernel test. -/
theorem forcingWeight_check0793 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 793 forcingWeightA0793
      forcingWeightB0793 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `794`. Computed during
elaboration. -/
def forcingWeightA0794 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 794)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `794`. Computed during
elaboration. -/
def forcingWeightB0794 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 794)

/-- The stored weights of the row `794` pass the kernel test. -/
theorem forcingWeight_check0794 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 794 forcingWeightA0794
      forcingWeightB0794 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `795`. Computed during
elaboration. -/
def forcingWeightA0795 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 795)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `795`. Computed during
elaboration. -/
def forcingWeightB0795 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 795)

/-- The stored weights of the row `795` pass the kernel test. -/
theorem forcingWeight_check0795 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 795 forcingWeightA0795
      forcingWeightB0795 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `796`. Computed during
elaboration. -/
def forcingWeightA0796 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 796)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `796`. Computed during
elaboration. -/
def forcingWeightB0796 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 796)

/-- The stored weights of the row `796` pass the kernel test. -/
theorem forcingWeight_check0796 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 796 forcingWeightA0796
      forcingWeightB0796 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `797`. Computed during
elaboration. -/
def forcingWeightA0797 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 797)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `797`. Computed during
elaboration. -/
def forcingWeightB0797 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 797)

/-- The stored weights of the row `797` pass the kernel test. -/
theorem forcingWeight_check0797 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 797 forcingWeightA0797
      forcingWeightB0797 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `798`. Computed during
elaboration. -/
def forcingWeightA0798 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 798)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `798`. Computed during
elaboration. -/
def forcingWeightB0798 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 798)

/-- The stored weights of the row `798` pass the kernel test. -/
theorem forcingWeight_check0798 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 798 forcingWeightA0798
      forcingWeightB0798 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `799`. Computed during
elaboration. -/
def forcingWeightA0799 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 799)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `799`. Computed during
elaboration. -/
def forcingWeightB0799 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 799)

/-- The stored weights of the row `799` pass the kernel test. -/
theorem forcingWeight_check0799 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 799 forcingWeightA0799
      forcingWeightB0799 = true := by
  cega

/-- The stored numerators `a` of the rows `768` to `799`. -/
def forcingWeightAs24 : List ℕ := [
  forcingWeightA0768, forcingWeightA0769, forcingWeightA0770, forcingWeightA0771,
  forcingWeightA0772, forcingWeightA0773, forcingWeightA0774, forcingWeightA0775,
  forcingWeightA0776, forcingWeightA0777, forcingWeightA0778, forcingWeightA0779,
  forcingWeightA0780, forcingWeightA0781, forcingWeightA0782, forcingWeightA0783,
  forcingWeightA0784, forcingWeightA0785, forcingWeightA0786, forcingWeightA0787,
  forcingWeightA0788, forcingWeightA0789, forcingWeightA0790, forcingWeightA0791,
  forcingWeightA0792, forcingWeightA0793, forcingWeightA0794, forcingWeightA0795,
  forcingWeightA0796, forcingWeightA0797, forcingWeightA0798, forcingWeightA0799]

/-- The stored numerators `b` of the rows `768` to `799`. -/
def forcingWeightBs24 : List ℕ := [
  forcingWeightB0768, forcingWeightB0769, forcingWeightB0770, forcingWeightB0771,
  forcingWeightB0772, forcingWeightB0773, forcingWeightB0774, forcingWeightB0775,
  forcingWeightB0776, forcingWeightB0777, forcingWeightB0778, forcingWeightB0779,
  forcingWeightB0780, forcingWeightB0781, forcingWeightB0782, forcingWeightB0783,
  forcingWeightB0784, forcingWeightB0785, forcingWeightB0786, forcingWeightB0787,
  forcingWeightB0788, forcingWeightB0789, forcingWeightB0790, forcingWeightB0791,
  forcingWeightB0792, forcingWeightB0793, forcingWeightB0794, forcingWeightB0795,
  forcingWeightB0796, forcingWeightB0797, forcingWeightB0798, forcingWeightB0799]

/-- The rows `768` to `799` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check24 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (768 + r)
      (forcingWeightAs24.getD r 0) (forcingWeightBs24.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0768
  · exact forcingWeight_check0769
  · exact forcingWeight_check0770
  · exact forcingWeight_check0771
  · exact forcingWeight_check0772
  · exact forcingWeight_check0773
  · exact forcingWeight_check0774
  · exact forcingWeight_check0775
  · exact forcingWeight_check0776
  · exact forcingWeight_check0777
  · exact forcingWeight_check0778
  · exact forcingWeight_check0779
  · exact forcingWeight_check0780
  · exact forcingWeight_check0781
  · exact forcingWeight_check0782
  · exact forcingWeight_check0783
  · exact forcingWeight_check0784
  · exact forcingWeight_check0785
  · exact forcingWeight_check0786
  · exact forcingWeight_check0787
  · exact forcingWeight_check0788
  · exact forcingWeight_check0789
  · exact forcingWeight_check0790
  · exact forcingWeight_check0791
  · exact forcingWeight_check0792
  · exact forcingWeight_check0793
  · exact forcingWeight_check0794
  · exact forcingWeight_check0795
  · exact forcingWeight_check0796
  · exact forcingWeight_check0797
  · exact forcingWeight_check0798
  · exact forcingWeight_check0799

end NavierStokes.Nonuniqueness.Exact.November
