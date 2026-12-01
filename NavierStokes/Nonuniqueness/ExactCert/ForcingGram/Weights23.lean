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
# The weights of the rows `736` to `767` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `736` to `767`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0736` to `forcingWeightA0767`, `forcingWeightB0736` to
  `forcingWeightB0767`: the stored numerators.
* `forcingWeight_check0736` to `forcingWeight_check0767`: the rows pass the test.
* `forcingWeightAs23`, `forcingWeightBs23`, `forcingWeights_check23`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `736`. Computed during
elaboration. -/
def forcingWeightA0736 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 736)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `736`. Computed during
elaboration. -/
def forcingWeightB0736 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 736)

/-- The stored weights of the row `736` pass the kernel test. -/
theorem forcingWeight_check0736 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 736 forcingWeightA0736
      forcingWeightB0736 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `737`. Computed during
elaboration. -/
def forcingWeightA0737 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 737)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `737`. Computed during
elaboration. -/
def forcingWeightB0737 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 737)

/-- The stored weights of the row `737` pass the kernel test. -/
theorem forcingWeight_check0737 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 737 forcingWeightA0737
      forcingWeightB0737 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `738`. Computed during
elaboration. -/
def forcingWeightA0738 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 738)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `738`. Computed during
elaboration. -/
def forcingWeightB0738 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 738)

/-- The stored weights of the row `738` pass the kernel test. -/
theorem forcingWeight_check0738 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 738 forcingWeightA0738
      forcingWeightB0738 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `739`. Computed during
elaboration. -/
def forcingWeightA0739 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 739)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `739`. Computed during
elaboration. -/
def forcingWeightB0739 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 739)

/-- The stored weights of the row `739` pass the kernel test. -/
theorem forcingWeight_check0739 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 739 forcingWeightA0739
      forcingWeightB0739 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `740`. Computed during
elaboration. -/
def forcingWeightA0740 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 740)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `740`. Computed during
elaboration. -/
def forcingWeightB0740 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 740)

/-- The stored weights of the row `740` pass the kernel test. -/
theorem forcingWeight_check0740 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 740 forcingWeightA0740
      forcingWeightB0740 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `741`. Computed during
elaboration. -/
def forcingWeightA0741 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 741)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `741`. Computed during
elaboration. -/
def forcingWeightB0741 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 741)

/-- The stored weights of the row `741` pass the kernel test. -/
theorem forcingWeight_check0741 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 741 forcingWeightA0741
      forcingWeightB0741 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `742`. Computed during
elaboration. -/
def forcingWeightA0742 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 742)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `742`. Computed during
elaboration. -/
def forcingWeightB0742 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 742)

/-- The stored weights of the row `742` pass the kernel test. -/
theorem forcingWeight_check0742 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 742 forcingWeightA0742
      forcingWeightB0742 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `743`. Computed during
elaboration. -/
def forcingWeightA0743 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 743)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `743`. Computed during
elaboration. -/
def forcingWeightB0743 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 743)

/-- The stored weights of the row `743` pass the kernel test. -/
theorem forcingWeight_check0743 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 743 forcingWeightA0743
      forcingWeightB0743 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `744`. Computed during
elaboration. -/
def forcingWeightA0744 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 744)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `744`. Computed during
elaboration. -/
def forcingWeightB0744 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 744)

/-- The stored weights of the row `744` pass the kernel test. -/
theorem forcingWeight_check0744 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 744 forcingWeightA0744
      forcingWeightB0744 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `745`. Computed during
elaboration. -/
def forcingWeightA0745 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 745)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `745`. Computed during
elaboration. -/
def forcingWeightB0745 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 745)

/-- The stored weights of the row `745` pass the kernel test. -/
theorem forcingWeight_check0745 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 745 forcingWeightA0745
      forcingWeightB0745 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `746`. Computed during
elaboration. -/
def forcingWeightA0746 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 746)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `746`. Computed during
elaboration. -/
def forcingWeightB0746 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 746)

/-- The stored weights of the row `746` pass the kernel test. -/
theorem forcingWeight_check0746 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 746 forcingWeightA0746
      forcingWeightB0746 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `747`. Computed during
elaboration. -/
def forcingWeightA0747 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 747)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `747`. Computed during
elaboration. -/
def forcingWeightB0747 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 747)

/-- The stored weights of the row `747` pass the kernel test. -/
theorem forcingWeight_check0747 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 747 forcingWeightA0747
      forcingWeightB0747 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `748`. Computed during
elaboration. -/
def forcingWeightA0748 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 748)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `748`. Computed during
elaboration. -/
def forcingWeightB0748 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 748)

/-- The stored weights of the row `748` pass the kernel test. -/
theorem forcingWeight_check0748 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 748 forcingWeightA0748
      forcingWeightB0748 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `749`. Computed during
elaboration. -/
def forcingWeightA0749 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 749)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `749`. Computed during
elaboration. -/
def forcingWeightB0749 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 749)

/-- The stored weights of the row `749` pass the kernel test. -/
theorem forcingWeight_check0749 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 749 forcingWeightA0749
      forcingWeightB0749 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `750`. Computed during
elaboration. -/
def forcingWeightA0750 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 750)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `750`. Computed during
elaboration. -/
def forcingWeightB0750 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 750)

/-- The stored weights of the row `750` pass the kernel test. -/
theorem forcingWeight_check0750 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 750 forcingWeightA0750
      forcingWeightB0750 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `751`. Computed during
elaboration. -/
def forcingWeightA0751 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 751)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `751`. Computed during
elaboration. -/
def forcingWeightB0751 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 751)

/-- The stored weights of the row `751` pass the kernel test. -/
theorem forcingWeight_check0751 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 751 forcingWeightA0751
      forcingWeightB0751 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `752`. Computed during
elaboration. -/
def forcingWeightA0752 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 752)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `752`. Computed during
elaboration. -/
def forcingWeightB0752 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 752)

/-- The stored weights of the row `752` pass the kernel test. -/
theorem forcingWeight_check0752 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 752 forcingWeightA0752
      forcingWeightB0752 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `753`. Computed during
elaboration. -/
def forcingWeightA0753 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 753)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `753`. Computed during
elaboration. -/
def forcingWeightB0753 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 753)

/-- The stored weights of the row `753` pass the kernel test. -/
theorem forcingWeight_check0753 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 753 forcingWeightA0753
      forcingWeightB0753 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `754`. Computed during
elaboration. -/
def forcingWeightA0754 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 754)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `754`. Computed during
elaboration. -/
def forcingWeightB0754 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 754)

/-- The stored weights of the row `754` pass the kernel test. -/
theorem forcingWeight_check0754 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 754 forcingWeightA0754
      forcingWeightB0754 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `755`. Computed during
elaboration. -/
def forcingWeightA0755 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 755)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `755`. Computed during
elaboration. -/
def forcingWeightB0755 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 755)

/-- The stored weights of the row `755` pass the kernel test. -/
theorem forcingWeight_check0755 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 755 forcingWeightA0755
      forcingWeightB0755 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `756`. Computed during
elaboration. -/
def forcingWeightA0756 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 756)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `756`. Computed during
elaboration. -/
def forcingWeightB0756 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 756)

/-- The stored weights of the row `756` pass the kernel test. -/
theorem forcingWeight_check0756 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 756 forcingWeightA0756
      forcingWeightB0756 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `757`. Computed during
elaboration. -/
def forcingWeightA0757 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 757)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `757`. Computed during
elaboration. -/
def forcingWeightB0757 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 757)

/-- The stored weights of the row `757` pass the kernel test. -/
theorem forcingWeight_check0757 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 757 forcingWeightA0757
      forcingWeightB0757 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `758`. Computed during
elaboration. -/
def forcingWeightA0758 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 758)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `758`. Computed during
elaboration. -/
def forcingWeightB0758 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 758)

/-- The stored weights of the row `758` pass the kernel test. -/
theorem forcingWeight_check0758 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 758 forcingWeightA0758
      forcingWeightB0758 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `759`. Computed during
elaboration. -/
def forcingWeightA0759 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 759)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `759`. Computed during
elaboration. -/
def forcingWeightB0759 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 759)

/-- The stored weights of the row `759` pass the kernel test. -/
theorem forcingWeight_check0759 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 759 forcingWeightA0759
      forcingWeightB0759 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `760`. Computed during
elaboration. -/
def forcingWeightA0760 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 760)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `760`. Computed during
elaboration. -/
def forcingWeightB0760 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 760)

/-- The stored weights of the row `760` pass the kernel test. -/
theorem forcingWeight_check0760 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 760 forcingWeightA0760
      forcingWeightB0760 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `761`. Computed during
elaboration. -/
def forcingWeightA0761 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 761)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `761`. Computed during
elaboration. -/
def forcingWeightB0761 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 761)

/-- The stored weights of the row `761` pass the kernel test. -/
theorem forcingWeight_check0761 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 761 forcingWeightA0761
      forcingWeightB0761 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `762`. Computed during
elaboration. -/
def forcingWeightA0762 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 762)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `762`. Computed during
elaboration. -/
def forcingWeightB0762 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 762)

/-- The stored weights of the row `762` pass the kernel test. -/
theorem forcingWeight_check0762 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 762 forcingWeightA0762
      forcingWeightB0762 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `763`. Computed during
elaboration. -/
def forcingWeightA0763 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 763)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `763`. Computed during
elaboration. -/
def forcingWeightB0763 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 763)

/-- The stored weights of the row `763` pass the kernel test. -/
theorem forcingWeight_check0763 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 763 forcingWeightA0763
      forcingWeightB0763 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `764`. Computed during
elaboration. -/
def forcingWeightA0764 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 764)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `764`. Computed during
elaboration. -/
def forcingWeightB0764 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 764)

/-- The stored weights of the row `764` pass the kernel test. -/
theorem forcingWeight_check0764 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 764 forcingWeightA0764
      forcingWeightB0764 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `765`. Computed during
elaboration. -/
def forcingWeightA0765 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 765)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `765`. Computed during
elaboration. -/
def forcingWeightB0765 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 765)

/-- The stored weights of the row `765` pass the kernel test. -/
theorem forcingWeight_check0765 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 765 forcingWeightA0765
      forcingWeightB0765 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `766`. Computed during
elaboration. -/
def forcingWeightA0766 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 766)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `766`. Computed during
elaboration. -/
def forcingWeightB0766 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 766)

/-- The stored weights of the row `766` pass the kernel test. -/
theorem forcingWeight_check0766 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 766 forcingWeightA0766
      forcingWeightB0766 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `767`. Computed during
elaboration. -/
def forcingWeightA0767 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 767)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `767`. Computed during
elaboration. -/
def forcingWeightB0767 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 767)

/-- The stored weights of the row `767` pass the kernel test. -/
theorem forcingWeight_check0767 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 767 forcingWeightA0767
      forcingWeightB0767 = true := by
  cega

/-- The stored numerators `a` of the rows `736` to `767`. -/
def forcingWeightAs23 : List ℕ := [
  forcingWeightA0736, forcingWeightA0737, forcingWeightA0738, forcingWeightA0739,
  forcingWeightA0740, forcingWeightA0741, forcingWeightA0742, forcingWeightA0743,
  forcingWeightA0744, forcingWeightA0745, forcingWeightA0746, forcingWeightA0747,
  forcingWeightA0748, forcingWeightA0749, forcingWeightA0750, forcingWeightA0751,
  forcingWeightA0752, forcingWeightA0753, forcingWeightA0754, forcingWeightA0755,
  forcingWeightA0756, forcingWeightA0757, forcingWeightA0758, forcingWeightA0759,
  forcingWeightA0760, forcingWeightA0761, forcingWeightA0762, forcingWeightA0763,
  forcingWeightA0764, forcingWeightA0765, forcingWeightA0766, forcingWeightA0767]

/-- The stored numerators `b` of the rows `736` to `767`. -/
def forcingWeightBs23 : List ℕ := [
  forcingWeightB0736, forcingWeightB0737, forcingWeightB0738, forcingWeightB0739,
  forcingWeightB0740, forcingWeightB0741, forcingWeightB0742, forcingWeightB0743,
  forcingWeightB0744, forcingWeightB0745, forcingWeightB0746, forcingWeightB0747,
  forcingWeightB0748, forcingWeightB0749, forcingWeightB0750, forcingWeightB0751,
  forcingWeightB0752, forcingWeightB0753, forcingWeightB0754, forcingWeightB0755,
  forcingWeightB0756, forcingWeightB0757, forcingWeightB0758, forcingWeightB0759,
  forcingWeightB0760, forcingWeightB0761, forcingWeightB0762, forcingWeightB0763,
  forcingWeightB0764, forcingWeightB0765, forcingWeightB0766, forcingWeightB0767]

/-- The rows `736` to `767` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check23 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (736 + r)
      (forcingWeightAs23.getD r 0) (forcingWeightBs23.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0736
  · exact forcingWeight_check0737
  · exact forcingWeight_check0738
  · exact forcingWeight_check0739
  · exact forcingWeight_check0740
  · exact forcingWeight_check0741
  · exact forcingWeight_check0742
  · exact forcingWeight_check0743
  · exact forcingWeight_check0744
  · exact forcingWeight_check0745
  · exact forcingWeight_check0746
  · exact forcingWeight_check0747
  · exact forcingWeight_check0748
  · exact forcingWeight_check0749
  · exact forcingWeight_check0750
  · exact forcingWeight_check0751
  · exact forcingWeight_check0752
  · exact forcingWeight_check0753
  · exact forcingWeight_check0754
  · exact forcingWeight_check0755
  · exact forcingWeight_check0756
  · exact forcingWeight_check0757
  · exact forcingWeight_check0758
  · exact forcingWeight_check0759
  · exact forcingWeight_check0760
  · exact forcingWeight_check0761
  · exact forcingWeight_check0762
  · exact forcingWeight_check0763
  · exact forcingWeight_check0764
  · exact forcingWeight_check0765
  · exact forcingWeight_check0766
  · exact forcingWeight_check0767

end NavierStokes.Nonuniqueness.Exact.November
