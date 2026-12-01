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
# The weights of the rows `800` to `831` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `800` to `831`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0800` to `forcingWeightA0831`, `forcingWeightB0800` to
  `forcingWeightB0831`: the stored numerators.
* `forcingWeight_check0800` to `forcingWeight_check0831`: the rows pass the test.
* `forcingWeightAs25`, `forcingWeightBs25`, `forcingWeights_check25`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `800`. Computed during
elaboration. -/
def forcingWeightA0800 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 800)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `800`. Computed during
elaboration. -/
def forcingWeightB0800 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 800)

/-- The stored weights of the row `800` pass the kernel test. -/
theorem forcingWeight_check0800 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 800 forcingWeightA0800
      forcingWeightB0800 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `801`. Computed during
elaboration. -/
def forcingWeightA0801 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 801)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `801`. Computed during
elaboration. -/
def forcingWeightB0801 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 801)

/-- The stored weights of the row `801` pass the kernel test. -/
theorem forcingWeight_check0801 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 801 forcingWeightA0801
      forcingWeightB0801 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `802`. Computed during
elaboration. -/
def forcingWeightA0802 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 802)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `802`. Computed during
elaboration. -/
def forcingWeightB0802 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 802)

/-- The stored weights of the row `802` pass the kernel test. -/
theorem forcingWeight_check0802 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 802 forcingWeightA0802
      forcingWeightB0802 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `803`. Computed during
elaboration. -/
def forcingWeightA0803 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 803)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `803`. Computed during
elaboration. -/
def forcingWeightB0803 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 803)

/-- The stored weights of the row `803` pass the kernel test. -/
theorem forcingWeight_check0803 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 803 forcingWeightA0803
      forcingWeightB0803 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `804`. Computed during
elaboration. -/
def forcingWeightA0804 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 804)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `804`. Computed during
elaboration. -/
def forcingWeightB0804 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 804)

/-- The stored weights of the row `804` pass the kernel test. -/
theorem forcingWeight_check0804 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 804 forcingWeightA0804
      forcingWeightB0804 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `805`. Computed during
elaboration. -/
def forcingWeightA0805 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 805)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `805`. Computed during
elaboration. -/
def forcingWeightB0805 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 805)

/-- The stored weights of the row `805` pass the kernel test. -/
theorem forcingWeight_check0805 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 805 forcingWeightA0805
      forcingWeightB0805 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `806`. Computed during
elaboration. -/
def forcingWeightA0806 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 806)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `806`. Computed during
elaboration. -/
def forcingWeightB0806 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 806)

/-- The stored weights of the row `806` pass the kernel test. -/
theorem forcingWeight_check0806 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 806 forcingWeightA0806
      forcingWeightB0806 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `807`. Computed during
elaboration. -/
def forcingWeightA0807 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 807)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `807`. Computed during
elaboration. -/
def forcingWeightB0807 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 807)

/-- The stored weights of the row `807` pass the kernel test. -/
theorem forcingWeight_check0807 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 807 forcingWeightA0807
      forcingWeightB0807 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `808`. Computed during
elaboration. -/
def forcingWeightA0808 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 808)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `808`. Computed during
elaboration. -/
def forcingWeightB0808 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 808)

/-- The stored weights of the row `808` pass the kernel test. -/
theorem forcingWeight_check0808 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 808 forcingWeightA0808
      forcingWeightB0808 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `809`. Computed during
elaboration. -/
def forcingWeightA0809 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 809)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `809`. Computed during
elaboration. -/
def forcingWeightB0809 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 809)

/-- The stored weights of the row `809` pass the kernel test. -/
theorem forcingWeight_check0809 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 809 forcingWeightA0809
      forcingWeightB0809 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `810`. Computed during
elaboration. -/
def forcingWeightA0810 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 810)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `810`. Computed during
elaboration. -/
def forcingWeightB0810 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 810)

/-- The stored weights of the row `810` pass the kernel test. -/
theorem forcingWeight_check0810 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 810 forcingWeightA0810
      forcingWeightB0810 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `811`. Computed during
elaboration. -/
def forcingWeightA0811 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 811)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `811`. Computed during
elaboration. -/
def forcingWeightB0811 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 811)

/-- The stored weights of the row `811` pass the kernel test. -/
theorem forcingWeight_check0811 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 811 forcingWeightA0811
      forcingWeightB0811 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `812`. Computed during
elaboration. -/
def forcingWeightA0812 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 812)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `812`. Computed during
elaboration. -/
def forcingWeightB0812 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 812)

/-- The stored weights of the row `812` pass the kernel test. -/
theorem forcingWeight_check0812 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 812 forcingWeightA0812
      forcingWeightB0812 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `813`. Computed during
elaboration. -/
def forcingWeightA0813 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 813)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `813`. Computed during
elaboration. -/
def forcingWeightB0813 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 813)

/-- The stored weights of the row `813` pass the kernel test. -/
theorem forcingWeight_check0813 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 813 forcingWeightA0813
      forcingWeightB0813 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `814`. Computed during
elaboration. -/
def forcingWeightA0814 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 814)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `814`. Computed during
elaboration. -/
def forcingWeightB0814 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 814)

/-- The stored weights of the row `814` pass the kernel test. -/
theorem forcingWeight_check0814 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 814 forcingWeightA0814
      forcingWeightB0814 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `815`. Computed during
elaboration. -/
def forcingWeightA0815 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 815)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `815`. Computed during
elaboration. -/
def forcingWeightB0815 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 815)

/-- The stored weights of the row `815` pass the kernel test. -/
theorem forcingWeight_check0815 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 815 forcingWeightA0815
      forcingWeightB0815 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `816`. Computed during
elaboration. -/
def forcingWeightA0816 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 816)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `816`. Computed during
elaboration. -/
def forcingWeightB0816 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 816)

/-- The stored weights of the row `816` pass the kernel test. -/
theorem forcingWeight_check0816 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 816 forcingWeightA0816
      forcingWeightB0816 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `817`. Computed during
elaboration. -/
def forcingWeightA0817 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 817)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `817`. Computed during
elaboration. -/
def forcingWeightB0817 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 817)

/-- The stored weights of the row `817` pass the kernel test. -/
theorem forcingWeight_check0817 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 817 forcingWeightA0817
      forcingWeightB0817 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `818`. Computed during
elaboration. -/
def forcingWeightA0818 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 818)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `818`. Computed during
elaboration. -/
def forcingWeightB0818 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 818)

/-- The stored weights of the row `818` pass the kernel test. -/
theorem forcingWeight_check0818 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 818 forcingWeightA0818
      forcingWeightB0818 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `819`. Computed during
elaboration. -/
def forcingWeightA0819 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 819)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `819`. Computed during
elaboration. -/
def forcingWeightB0819 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 819)

/-- The stored weights of the row `819` pass the kernel test. -/
theorem forcingWeight_check0819 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 819 forcingWeightA0819
      forcingWeightB0819 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `820`. Computed during
elaboration. -/
def forcingWeightA0820 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 820)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `820`. Computed during
elaboration. -/
def forcingWeightB0820 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 820)

/-- The stored weights of the row `820` pass the kernel test. -/
theorem forcingWeight_check0820 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 820 forcingWeightA0820
      forcingWeightB0820 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `821`. Computed during
elaboration. -/
def forcingWeightA0821 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 821)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `821`. Computed during
elaboration. -/
def forcingWeightB0821 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 821)

/-- The stored weights of the row `821` pass the kernel test. -/
theorem forcingWeight_check0821 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 821 forcingWeightA0821
      forcingWeightB0821 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `822`. Computed during
elaboration. -/
def forcingWeightA0822 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 822)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `822`. Computed during
elaboration. -/
def forcingWeightB0822 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 822)

/-- The stored weights of the row `822` pass the kernel test. -/
theorem forcingWeight_check0822 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 822 forcingWeightA0822
      forcingWeightB0822 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `823`. Computed during
elaboration. -/
def forcingWeightA0823 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 823)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `823`. Computed during
elaboration. -/
def forcingWeightB0823 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 823)

/-- The stored weights of the row `823` pass the kernel test. -/
theorem forcingWeight_check0823 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 823 forcingWeightA0823
      forcingWeightB0823 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `824`. Computed during
elaboration. -/
def forcingWeightA0824 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 824)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `824`. Computed during
elaboration. -/
def forcingWeightB0824 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 824)

/-- The stored weights of the row `824` pass the kernel test. -/
theorem forcingWeight_check0824 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 824 forcingWeightA0824
      forcingWeightB0824 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `825`. Computed during
elaboration. -/
def forcingWeightA0825 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 825)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `825`. Computed during
elaboration. -/
def forcingWeightB0825 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 825)

/-- The stored weights of the row `825` pass the kernel test. -/
theorem forcingWeight_check0825 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 825 forcingWeightA0825
      forcingWeightB0825 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `826`. Computed during
elaboration. -/
def forcingWeightA0826 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 826)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `826`. Computed during
elaboration. -/
def forcingWeightB0826 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 826)

/-- The stored weights of the row `826` pass the kernel test. -/
theorem forcingWeight_check0826 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 826 forcingWeightA0826
      forcingWeightB0826 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `827`. Computed during
elaboration. -/
def forcingWeightA0827 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 827)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `827`. Computed during
elaboration. -/
def forcingWeightB0827 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 827)

/-- The stored weights of the row `827` pass the kernel test. -/
theorem forcingWeight_check0827 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 827 forcingWeightA0827
      forcingWeightB0827 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `828`. Computed during
elaboration. -/
def forcingWeightA0828 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 828)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `828`. Computed during
elaboration. -/
def forcingWeightB0828 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 828)

/-- The stored weights of the row `828` pass the kernel test. -/
theorem forcingWeight_check0828 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 828 forcingWeightA0828
      forcingWeightB0828 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `829`. Computed during
elaboration. -/
def forcingWeightA0829 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 829)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `829`. Computed during
elaboration. -/
def forcingWeightB0829 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 829)

/-- The stored weights of the row `829` pass the kernel test. -/
theorem forcingWeight_check0829 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 829 forcingWeightA0829
      forcingWeightB0829 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `830`. Computed during
elaboration. -/
def forcingWeightA0830 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 830)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `830`. Computed during
elaboration. -/
def forcingWeightB0830 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 830)

/-- The stored weights of the row `830` pass the kernel test. -/
theorem forcingWeight_check0830 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 830 forcingWeightA0830
      forcingWeightB0830 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `831`. Computed during
elaboration. -/
def forcingWeightA0831 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 831)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `831`. Computed during
elaboration. -/
def forcingWeightB0831 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 831)

/-- The stored weights of the row `831` pass the kernel test. -/
theorem forcingWeight_check0831 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 831 forcingWeightA0831
      forcingWeightB0831 = true := by
  cega

/-- The stored numerators `a` of the rows `800` to `831`. -/
def forcingWeightAs25 : List ℕ := [
  forcingWeightA0800, forcingWeightA0801, forcingWeightA0802, forcingWeightA0803,
  forcingWeightA0804, forcingWeightA0805, forcingWeightA0806, forcingWeightA0807,
  forcingWeightA0808, forcingWeightA0809, forcingWeightA0810, forcingWeightA0811,
  forcingWeightA0812, forcingWeightA0813, forcingWeightA0814, forcingWeightA0815,
  forcingWeightA0816, forcingWeightA0817, forcingWeightA0818, forcingWeightA0819,
  forcingWeightA0820, forcingWeightA0821, forcingWeightA0822, forcingWeightA0823,
  forcingWeightA0824, forcingWeightA0825, forcingWeightA0826, forcingWeightA0827,
  forcingWeightA0828, forcingWeightA0829, forcingWeightA0830, forcingWeightA0831]

/-- The stored numerators `b` of the rows `800` to `831`. -/
def forcingWeightBs25 : List ℕ := [
  forcingWeightB0800, forcingWeightB0801, forcingWeightB0802, forcingWeightB0803,
  forcingWeightB0804, forcingWeightB0805, forcingWeightB0806, forcingWeightB0807,
  forcingWeightB0808, forcingWeightB0809, forcingWeightB0810, forcingWeightB0811,
  forcingWeightB0812, forcingWeightB0813, forcingWeightB0814, forcingWeightB0815,
  forcingWeightB0816, forcingWeightB0817, forcingWeightB0818, forcingWeightB0819,
  forcingWeightB0820, forcingWeightB0821, forcingWeightB0822, forcingWeightB0823,
  forcingWeightB0824, forcingWeightB0825, forcingWeightB0826, forcingWeightB0827,
  forcingWeightB0828, forcingWeightB0829, forcingWeightB0830, forcingWeightB0831]

/-- The rows `800` to `831` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check25 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (800 + r)
      (forcingWeightAs25.getD r 0) (forcingWeightBs25.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0800
  · exact forcingWeight_check0801
  · exact forcingWeight_check0802
  · exact forcingWeight_check0803
  · exact forcingWeight_check0804
  · exact forcingWeight_check0805
  · exact forcingWeight_check0806
  · exact forcingWeight_check0807
  · exact forcingWeight_check0808
  · exact forcingWeight_check0809
  · exact forcingWeight_check0810
  · exact forcingWeight_check0811
  · exact forcingWeight_check0812
  · exact forcingWeight_check0813
  · exact forcingWeight_check0814
  · exact forcingWeight_check0815
  · exact forcingWeight_check0816
  · exact forcingWeight_check0817
  · exact forcingWeight_check0818
  · exact forcingWeight_check0819
  · exact forcingWeight_check0820
  · exact forcingWeight_check0821
  · exact forcingWeight_check0822
  · exact forcingWeight_check0823
  · exact forcingWeight_check0824
  · exact forcingWeight_check0825
  · exact forcingWeight_check0826
  · exact forcingWeight_check0827
  · exact forcingWeight_check0828
  · exact forcingWeight_check0829
  · exact forcingWeight_check0830
  · exact forcingWeight_check0831

end NavierStokes.Nonuniqueness.Exact.November
