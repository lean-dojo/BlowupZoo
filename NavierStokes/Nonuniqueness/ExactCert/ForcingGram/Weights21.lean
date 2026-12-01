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
# The weights of the rows `672` to `703` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `672` to `703`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0672` to `forcingWeightA0703`, `forcingWeightB0672` to
  `forcingWeightB0703`: the stored numerators.
* `forcingWeight_check0672` to `forcingWeight_check0703`: the rows pass the test.
* `forcingWeightAs21`, `forcingWeightBs21`, `forcingWeights_check21`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `672`. Computed during
elaboration. -/
def forcingWeightA0672 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 672)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `672`. Computed during
elaboration. -/
def forcingWeightB0672 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 672)

/-- The stored weights of the row `672` pass the kernel test. -/
theorem forcingWeight_check0672 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 672 forcingWeightA0672
      forcingWeightB0672 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `673`. Computed during
elaboration. -/
def forcingWeightA0673 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 673)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `673`. Computed during
elaboration. -/
def forcingWeightB0673 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 673)

/-- The stored weights of the row `673` pass the kernel test. -/
theorem forcingWeight_check0673 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 673 forcingWeightA0673
      forcingWeightB0673 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `674`. Computed during
elaboration. -/
def forcingWeightA0674 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 674)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `674`. Computed during
elaboration. -/
def forcingWeightB0674 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 674)

/-- The stored weights of the row `674` pass the kernel test. -/
theorem forcingWeight_check0674 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 674 forcingWeightA0674
      forcingWeightB0674 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `675`. Computed during
elaboration. -/
def forcingWeightA0675 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 675)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `675`. Computed during
elaboration. -/
def forcingWeightB0675 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 675)

/-- The stored weights of the row `675` pass the kernel test. -/
theorem forcingWeight_check0675 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 675 forcingWeightA0675
      forcingWeightB0675 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `676`. Computed during
elaboration. -/
def forcingWeightA0676 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 676)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `676`. Computed during
elaboration. -/
def forcingWeightB0676 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 676)

/-- The stored weights of the row `676` pass the kernel test. -/
theorem forcingWeight_check0676 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 676 forcingWeightA0676
      forcingWeightB0676 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `677`. Computed during
elaboration. -/
def forcingWeightA0677 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 677)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `677`. Computed during
elaboration. -/
def forcingWeightB0677 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 677)

/-- The stored weights of the row `677` pass the kernel test. -/
theorem forcingWeight_check0677 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 677 forcingWeightA0677
      forcingWeightB0677 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `678`. Computed during
elaboration. -/
def forcingWeightA0678 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 678)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `678`. Computed during
elaboration. -/
def forcingWeightB0678 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 678)

/-- The stored weights of the row `678` pass the kernel test. -/
theorem forcingWeight_check0678 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 678 forcingWeightA0678
      forcingWeightB0678 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `679`. Computed during
elaboration. -/
def forcingWeightA0679 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 679)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `679`. Computed during
elaboration. -/
def forcingWeightB0679 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 679)

/-- The stored weights of the row `679` pass the kernel test. -/
theorem forcingWeight_check0679 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 679 forcingWeightA0679
      forcingWeightB0679 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `680`. Computed during
elaboration. -/
def forcingWeightA0680 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 680)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `680`. Computed during
elaboration. -/
def forcingWeightB0680 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 680)

/-- The stored weights of the row `680` pass the kernel test. -/
theorem forcingWeight_check0680 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 680 forcingWeightA0680
      forcingWeightB0680 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `681`. Computed during
elaboration. -/
def forcingWeightA0681 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 681)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `681`. Computed during
elaboration. -/
def forcingWeightB0681 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 681)

/-- The stored weights of the row `681` pass the kernel test. -/
theorem forcingWeight_check0681 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 681 forcingWeightA0681
      forcingWeightB0681 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `682`. Computed during
elaboration. -/
def forcingWeightA0682 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 682)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `682`. Computed during
elaboration. -/
def forcingWeightB0682 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 682)

/-- The stored weights of the row `682` pass the kernel test. -/
theorem forcingWeight_check0682 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 682 forcingWeightA0682
      forcingWeightB0682 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `683`. Computed during
elaboration. -/
def forcingWeightA0683 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 683)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `683`. Computed during
elaboration. -/
def forcingWeightB0683 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 683)

/-- The stored weights of the row `683` pass the kernel test. -/
theorem forcingWeight_check0683 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 683 forcingWeightA0683
      forcingWeightB0683 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `684`. Computed during
elaboration. -/
def forcingWeightA0684 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 684)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `684`. Computed during
elaboration. -/
def forcingWeightB0684 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 684)

/-- The stored weights of the row `684` pass the kernel test. -/
theorem forcingWeight_check0684 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 684 forcingWeightA0684
      forcingWeightB0684 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `685`. Computed during
elaboration. -/
def forcingWeightA0685 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 685)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `685`. Computed during
elaboration. -/
def forcingWeightB0685 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 685)

/-- The stored weights of the row `685` pass the kernel test. -/
theorem forcingWeight_check0685 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 685 forcingWeightA0685
      forcingWeightB0685 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `686`. Computed during
elaboration. -/
def forcingWeightA0686 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 686)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `686`. Computed during
elaboration. -/
def forcingWeightB0686 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 686)

/-- The stored weights of the row `686` pass the kernel test. -/
theorem forcingWeight_check0686 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 686 forcingWeightA0686
      forcingWeightB0686 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `687`. Computed during
elaboration. -/
def forcingWeightA0687 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 687)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `687`. Computed during
elaboration. -/
def forcingWeightB0687 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 687)

/-- The stored weights of the row `687` pass the kernel test. -/
theorem forcingWeight_check0687 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 687 forcingWeightA0687
      forcingWeightB0687 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `688`. Computed during
elaboration. -/
def forcingWeightA0688 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 688)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `688`. Computed during
elaboration. -/
def forcingWeightB0688 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 688)

/-- The stored weights of the row `688` pass the kernel test. -/
theorem forcingWeight_check0688 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 688 forcingWeightA0688
      forcingWeightB0688 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `689`. Computed during
elaboration. -/
def forcingWeightA0689 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 689)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `689`. Computed during
elaboration. -/
def forcingWeightB0689 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 689)

/-- The stored weights of the row `689` pass the kernel test. -/
theorem forcingWeight_check0689 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 689 forcingWeightA0689
      forcingWeightB0689 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `690`. Computed during
elaboration. -/
def forcingWeightA0690 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 690)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `690`. Computed during
elaboration. -/
def forcingWeightB0690 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 690)

/-- The stored weights of the row `690` pass the kernel test. -/
theorem forcingWeight_check0690 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 690 forcingWeightA0690
      forcingWeightB0690 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `691`. Computed during
elaboration. -/
def forcingWeightA0691 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 691)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `691`. Computed during
elaboration. -/
def forcingWeightB0691 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 691)

/-- The stored weights of the row `691` pass the kernel test. -/
theorem forcingWeight_check0691 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 691 forcingWeightA0691
      forcingWeightB0691 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `692`. Computed during
elaboration. -/
def forcingWeightA0692 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 692)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `692`. Computed during
elaboration. -/
def forcingWeightB0692 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 692)

/-- The stored weights of the row `692` pass the kernel test. -/
theorem forcingWeight_check0692 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 692 forcingWeightA0692
      forcingWeightB0692 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `693`. Computed during
elaboration. -/
def forcingWeightA0693 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 693)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `693`. Computed during
elaboration. -/
def forcingWeightB0693 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 693)

/-- The stored weights of the row `693` pass the kernel test. -/
theorem forcingWeight_check0693 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 693 forcingWeightA0693
      forcingWeightB0693 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `694`. Computed during
elaboration. -/
def forcingWeightA0694 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 694)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `694`. Computed during
elaboration. -/
def forcingWeightB0694 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 694)

/-- The stored weights of the row `694` pass the kernel test. -/
theorem forcingWeight_check0694 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 694 forcingWeightA0694
      forcingWeightB0694 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `695`. Computed during
elaboration. -/
def forcingWeightA0695 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 695)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `695`. Computed during
elaboration. -/
def forcingWeightB0695 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 695)

/-- The stored weights of the row `695` pass the kernel test. -/
theorem forcingWeight_check0695 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 695 forcingWeightA0695
      forcingWeightB0695 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `696`. Computed during
elaboration. -/
def forcingWeightA0696 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 696)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `696`. Computed during
elaboration. -/
def forcingWeightB0696 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 696)

/-- The stored weights of the row `696` pass the kernel test. -/
theorem forcingWeight_check0696 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 696 forcingWeightA0696
      forcingWeightB0696 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `697`. Computed during
elaboration. -/
def forcingWeightA0697 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 697)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `697`. Computed during
elaboration. -/
def forcingWeightB0697 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 697)

/-- The stored weights of the row `697` pass the kernel test. -/
theorem forcingWeight_check0697 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 697 forcingWeightA0697
      forcingWeightB0697 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `698`. Computed during
elaboration. -/
def forcingWeightA0698 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 698)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `698`. Computed during
elaboration. -/
def forcingWeightB0698 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 698)

/-- The stored weights of the row `698` pass the kernel test. -/
theorem forcingWeight_check0698 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 698 forcingWeightA0698
      forcingWeightB0698 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `699`. Computed during
elaboration. -/
def forcingWeightA0699 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 699)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `699`. Computed during
elaboration. -/
def forcingWeightB0699 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 699)

/-- The stored weights of the row `699` pass the kernel test. -/
theorem forcingWeight_check0699 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 699 forcingWeightA0699
      forcingWeightB0699 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `700`. Computed during
elaboration. -/
def forcingWeightA0700 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 700)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `700`. Computed during
elaboration. -/
def forcingWeightB0700 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 700)

/-- The stored weights of the row `700` pass the kernel test. -/
theorem forcingWeight_check0700 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 700 forcingWeightA0700
      forcingWeightB0700 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `701`. Computed during
elaboration. -/
def forcingWeightA0701 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 701)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `701`. Computed during
elaboration. -/
def forcingWeightB0701 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 701)

/-- The stored weights of the row `701` pass the kernel test. -/
theorem forcingWeight_check0701 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 701 forcingWeightA0701
      forcingWeightB0701 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `702`. Computed during
elaboration. -/
def forcingWeightA0702 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 702)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `702`. Computed during
elaboration. -/
def forcingWeightB0702 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 702)

/-- The stored weights of the row `702` pass the kernel test. -/
theorem forcingWeight_check0702 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 702 forcingWeightA0702
      forcingWeightB0702 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `703`. Computed during
elaboration. -/
def forcingWeightA0703 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 703)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `703`. Computed during
elaboration. -/
def forcingWeightB0703 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 703)

/-- The stored weights of the row `703` pass the kernel test. -/
theorem forcingWeight_check0703 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 703 forcingWeightA0703
      forcingWeightB0703 = true := by
  cega

/-- The stored numerators `a` of the rows `672` to `703`. -/
def forcingWeightAs21 : List ℕ := [
  forcingWeightA0672, forcingWeightA0673, forcingWeightA0674, forcingWeightA0675,
  forcingWeightA0676, forcingWeightA0677, forcingWeightA0678, forcingWeightA0679,
  forcingWeightA0680, forcingWeightA0681, forcingWeightA0682, forcingWeightA0683,
  forcingWeightA0684, forcingWeightA0685, forcingWeightA0686, forcingWeightA0687,
  forcingWeightA0688, forcingWeightA0689, forcingWeightA0690, forcingWeightA0691,
  forcingWeightA0692, forcingWeightA0693, forcingWeightA0694, forcingWeightA0695,
  forcingWeightA0696, forcingWeightA0697, forcingWeightA0698, forcingWeightA0699,
  forcingWeightA0700, forcingWeightA0701, forcingWeightA0702, forcingWeightA0703]

/-- The stored numerators `b` of the rows `672` to `703`. -/
def forcingWeightBs21 : List ℕ := [
  forcingWeightB0672, forcingWeightB0673, forcingWeightB0674, forcingWeightB0675,
  forcingWeightB0676, forcingWeightB0677, forcingWeightB0678, forcingWeightB0679,
  forcingWeightB0680, forcingWeightB0681, forcingWeightB0682, forcingWeightB0683,
  forcingWeightB0684, forcingWeightB0685, forcingWeightB0686, forcingWeightB0687,
  forcingWeightB0688, forcingWeightB0689, forcingWeightB0690, forcingWeightB0691,
  forcingWeightB0692, forcingWeightB0693, forcingWeightB0694, forcingWeightB0695,
  forcingWeightB0696, forcingWeightB0697, forcingWeightB0698, forcingWeightB0699,
  forcingWeightB0700, forcingWeightB0701, forcingWeightB0702, forcingWeightB0703]

/-- The rows `672` to `703` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check21 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (672 + r)
      (forcingWeightAs21.getD r 0) (forcingWeightBs21.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0672
  · exact forcingWeight_check0673
  · exact forcingWeight_check0674
  · exact forcingWeight_check0675
  · exact forcingWeight_check0676
  · exact forcingWeight_check0677
  · exact forcingWeight_check0678
  · exact forcingWeight_check0679
  · exact forcingWeight_check0680
  · exact forcingWeight_check0681
  · exact forcingWeight_check0682
  · exact forcingWeight_check0683
  · exact forcingWeight_check0684
  · exact forcingWeight_check0685
  · exact forcingWeight_check0686
  · exact forcingWeight_check0687
  · exact forcingWeight_check0688
  · exact forcingWeight_check0689
  · exact forcingWeight_check0690
  · exact forcingWeight_check0691
  · exact forcingWeight_check0692
  · exact forcingWeight_check0693
  · exact forcingWeight_check0694
  · exact forcingWeight_check0695
  · exact forcingWeight_check0696
  · exact forcingWeight_check0697
  · exact forcingWeight_check0698
  · exact forcingWeight_check0699
  · exact forcingWeight_check0700
  · exact forcingWeight_check0701
  · exact forcingWeight_check0702
  · exact forcingWeight_check0703

end NavierStokes.Nonuniqueness.Exact.November
