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
# The weights of the rows `896` to `927` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `896` to `927`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0896` to `forcingWeightA0927`, `forcingWeightB0896` to
  `forcingWeightB0927`: the stored numerators.
* `forcingWeight_check0896` to `forcingWeight_check0927`: the rows pass the test.
* `forcingWeightAs28`, `forcingWeightBs28`, `forcingWeights_check28`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `896`. Computed during
elaboration. -/
def forcingWeightA0896 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 896)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `896`. Computed during
elaboration. -/
def forcingWeightB0896 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 896)

/-- The stored weights of the row `896` pass the kernel test. -/
theorem forcingWeight_check0896 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 896 forcingWeightA0896
      forcingWeightB0896 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `897`. Computed during
elaboration. -/
def forcingWeightA0897 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 897)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `897`. Computed during
elaboration. -/
def forcingWeightB0897 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 897)

/-- The stored weights of the row `897` pass the kernel test. -/
theorem forcingWeight_check0897 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 897 forcingWeightA0897
      forcingWeightB0897 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `898`. Computed during
elaboration. -/
def forcingWeightA0898 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 898)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `898`. Computed during
elaboration. -/
def forcingWeightB0898 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 898)

/-- The stored weights of the row `898` pass the kernel test. -/
theorem forcingWeight_check0898 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 898 forcingWeightA0898
      forcingWeightB0898 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `899`. Computed during
elaboration. -/
def forcingWeightA0899 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 899)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `899`. Computed during
elaboration. -/
def forcingWeightB0899 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 899)

/-- The stored weights of the row `899` pass the kernel test. -/
theorem forcingWeight_check0899 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 899 forcingWeightA0899
      forcingWeightB0899 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `900`. Computed during
elaboration. -/
def forcingWeightA0900 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 900)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `900`. Computed during
elaboration. -/
def forcingWeightB0900 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 900)

/-- The stored weights of the row `900` pass the kernel test. -/
theorem forcingWeight_check0900 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 900 forcingWeightA0900
      forcingWeightB0900 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `901`. Computed during
elaboration. -/
def forcingWeightA0901 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 901)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `901`. Computed during
elaboration. -/
def forcingWeightB0901 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 901)

/-- The stored weights of the row `901` pass the kernel test. -/
theorem forcingWeight_check0901 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 901 forcingWeightA0901
      forcingWeightB0901 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `902`. Computed during
elaboration. -/
def forcingWeightA0902 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 902)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `902`. Computed during
elaboration. -/
def forcingWeightB0902 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 902)

/-- The stored weights of the row `902` pass the kernel test. -/
theorem forcingWeight_check0902 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 902 forcingWeightA0902
      forcingWeightB0902 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `903`. Computed during
elaboration. -/
def forcingWeightA0903 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 903)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `903`. Computed during
elaboration. -/
def forcingWeightB0903 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 903)

/-- The stored weights of the row `903` pass the kernel test. -/
theorem forcingWeight_check0903 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 903 forcingWeightA0903
      forcingWeightB0903 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `904`. Computed during
elaboration. -/
def forcingWeightA0904 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 904)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `904`. Computed during
elaboration. -/
def forcingWeightB0904 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 904)

/-- The stored weights of the row `904` pass the kernel test. -/
theorem forcingWeight_check0904 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 904 forcingWeightA0904
      forcingWeightB0904 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `905`. Computed during
elaboration. -/
def forcingWeightA0905 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 905)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `905`. Computed during
elaboration. -/
def forcingWeightB0905 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 905)

/-- The stored weights of the row `905` pass the kernel test. -/
theorem forcingWeight_check0905 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 905 forcingWeightA0905
      forcingWeightB0905 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `906`. Computed during
elaboration. -/
def forcingWeightA0906 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 906)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `906`. Computed during
elaboration. -/
def forcingWeightB0906 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 906)

/-- The stored weights of the row `906` pass the kernel test. -/
theorem forcingWeight_check0906 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 906 forcingWeightA0906
      forcingWeightB0906 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `907`. Computed during
elaboration. -/
def forcingWeightA0907 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 907)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `907`. Computed during
elaboration. -/
def forcingWeightB0907 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 907)

/-- The stored weights of the row `907` pass the kernel test. -/
theorem forcingWeight_check0907 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 907 forcingWeightA0907
      forcingWeightB0907 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `908`. Computed during
elaboration. -/
def forcingWeightA0908 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 908)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `908`. Computed during
elaboration. -/
def forcingWeightB0908 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 908)

/-- The stored weights of the row `908` pass the kernel test. -/
theorem forcingWeight_check0908 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 908 forcingWeightA0908
      forcingWeightB0908 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `909`. Computed during
elaboration. -/
def forcingWeightA0909 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 909)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `909`. Computed during
elaboration. -/
def forcingWeightB0909 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 909)

/-- The stored weights of the row `909` pass the kernel test. -/
theorem forcingWeight_check0909 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 909 forcingWeightA0909
      forcingWeightB0909 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `910`. Computed during
elaboration. -/
def forcingWeightA0910 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 910)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `910`. Computed during
elaboration. -/
def forcingWeightB0910 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 910)

/-- The stored weights of the row `910` pass the kernel test. -/
theorem forcingWeight_check0910 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 910 forcingWeightA0910
      forcingWeightB0910 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `911`. Computed during
elaboration. -/
def forcingWeightA0911 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 911)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `911`. Computed during
elaboration. -/
def forcingWeightB0911 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 911)

/-- The stored weights of the row `911` pass the kernel test. -/
theorem forcingWeight_check0911 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 911 forcingWeightA0911
      forcingWeightB0911 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `912`. Computed during
elaboration. -/
def forcingWeightA0912 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 912)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `912`. Computed during
elaboration. -/
def forcingWeightB0912 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 912)

/-- The stored weights of the row `912` pass the kernel test. -/
theorem forcingWeight_check0912 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 912 forcingWeightA0912
      forcingWeightB0912 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `913`. Computed during
elaboration. -/
def forcingWeightA0913 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 913)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `913`. Computed during
elaboration. -/
def forcingWeightB0913 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 913)

/-- The stored weights of the row `913` pass the kernel test. -/
theorem forcingWeight_check0913 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 913 forcingWeightA0913
      forcingWeightB0913 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `914`. Computed during
elaboration. -/
def forcingWeightA0914 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 914)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `914`. Computed during
elaboration. -/
def forcingWeightB0914 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 914)

/-- The stored weights of the row `914` pass the kernel test. -/
theorem forcingWeight_check0914 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 914 forcingWeightA0914
      forcingWeightB0914 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `915`. Computed during
elaboration. -/
def forcingWeightA0915 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 915)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `915`. Computed during
elaboration. -/
def forcingWeightB0915 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 915)

/-- The stored weights of the row `915` pass the kernel test. -/
theorem forcingWeight_check0915 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 915 forcingWeightA0915
      forcingWeightB0915 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `916`. Computed during
elaboration. -/
def forcingWeightA0916 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 916)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `916`. Computed during
elaboration. -/
def forcingWeightB0916 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 916)

/-- The stored weights of the row `916` pass the kernel test. -/
theorem forcingWeight_check0916 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 916 forcingWeightA0916
      forcingWeightB0916 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `917`. Computed during
elaboration. -/
def forcingWeightA0917 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 917)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `917`. Computed during
elaboration. -/
def forcingWeightB0917 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 917)

/-- The stored weights of the row `917` pass the kernel test. -/
theorem forcingWeight_check0917 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 917 forcingWeightA0917
      forcingWeightB0917 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `918`. Computed during
elaboration. -/
def forcingWeightA0918 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 918)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `918`. Computed during
elaboration. -/
def forcingWeightB0918 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 918)

/-- The stored weights of the row `918` pass the kernel test. -/
theorem forcingWeight_check0918 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 918 forcingWeightA0918
      forcingWeightB0918 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `919`. Computed during
elaboration. -/
def forcingWeightA0919 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 919)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `919`. Computed during
elaboration. -/
def forcingWeightB0919 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 919)

/-- The stored weights of the row `919` pass the kernel test. -/
theorem forcingWeight_check0919 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 919 forcingWeightA0919
      forcingWeightB0919 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `920`. Computed during
elaboration. -/
def forcingWeightA0920 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 920)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `920`. Computed during
elaboration. -/
def forcingWeightB0920 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 920)

/-- The stored weights of the row `920` pass the kernel test. -/
theorem forcingWeight_check0920 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 920 forcingWeightA0920
      forcingWeightB0920 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `921`. Computed during
elaboration. -/
def forcingWeightA0921 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 921)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `921`. Computed during
elaboration. -/
def forcingWeightB0921 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 921)

/-- The stored weights of the row `921` pass the kernel test. -/
theorem forcingWeight_check0921 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 921 forcingWeightA0921
      forcingWeightB0921 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `922`. Computed during
elaboration. -/
def forcingWeightA0922 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 922)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `922`. Computed during
elaboration. -/
def forcingWeightB0922 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 922)

/-- The stored weights of the row `922` pass the kernel test. -/
theorem forcingWeight_check0922 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 922 forcingWeightA0922
      forcingWeightB0922 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `923`. Computed during
elaboration. -/
def forcingWeightA0923 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 923)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `923`. Computed during
elaboration. -/
def forcingWeightB0923 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 923)

/-- The stored weights of the row `923` pass the kernel test. -/
theorem forcingWeight_check0923 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 923 forcingWeightA0923
      forcingWeightB0923 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `924`. Computed during
elaboration. -/
def forcingWeightA0924 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 924)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `924`. Computed during
elaboration. -/
def forcingWeightB0924 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 924)

/-- The stored weights of the row `924` pass the kernel test. -/
theorem forcingWeight_check0924 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 924 forcingWeightA0924
      forcingWeightB0924 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `925`. Computed during
elaboration. -/
def forcingWeightA0925 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 925)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `925`. Computed during
elaboration. -/
def forcingWeightB0925 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 925)

/-- The stored weights of the row `925` pass the kernel test. -/
theorem forcingWeight_check0925 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 925 forcingWeightA0925
      forcingWeightB0925 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `926`. Computed during
elaboration. -/
def forcingWeightA0926 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 926)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `926`. Computed during
elaboration. -/
def forcingWeightB0926 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 926)

/-- The stored weights of the row `926` pass the kernel test. -/
theorem forcingWeight_check0926 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 926 forcingWeightA0926
      forcingWeightB0926 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `927`. Computed during
elaboration. -/
def forcingWeightA0927 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 927)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `927`. Computed during
elaboration. -/
def forcingWeightB0927 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 927)

/-- The stored weights of the row `927` pass the kernel test. -/
theorem forcingWeight_check0927 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 927 forcingWeightA0927
      forcingWeightB0927 = true := by
  cega

/-- The stored numerators `a` of the rows `896` to `927`. -/
def forcingWeightAs28 : List ℕ := [
  forcingWeightA0896, forcingWeightA0897, forcingWeightA0898, forcingWeightA0899,
  forcingWeightA0900, forcingWeightA0901, forcingWeightA0902, forcingWeightA0903,
  forcingWeightA0904, forcingWeightA0905, forcingWeightA0906, forcingWeightA0907,
  forcingWeightA0908, forcingWeightA0909, forcingWeightA0910, forcingWeightA0911,
  forcingWeightA0912, forcingWeightA0913, forcingWeightA0914, forcingWeightA0915,
  forcingWeightA0916, forcingWeightA0917, forcingWeightA0918, forcingWeightA0919,
  forcingWeightA0920, forcingWeightA0921, forcingWeightA0922, forcingWeightA0923,
  forcingWeightA0924, forcingWeightA0925, forcingWeightA0926, forcingWeightA0927]

/-- The stored numerators `b` of the rows `896` to `927`. -/
def forcingWeightBs28 : List ℕ := [
  forcingWeightB0896, forcingWeightB0897, forcingWeightB0898, forcingWeightB0899,
  forcingWeightB0900, forcingWeightB0901, forcingWeightB0902, forcingWeightB0903,
  forcingWeightB0904, forcingWeightB0905, forcingWeightB0906, forcingWeightB0907,
  forcingWeightB0908, forcingWeightB0909, forcingWeightB0910, forcingWeightB0911,
  forcingWeightB0912, forcingWeightB0913, forcingWeightB0914, forcingWeightB0915,
  forcingWeightB0916, forcingWeightB0917, forcingWeightB0918, forcingWeightB0919,
  forcingWeightB0920, forcingWeightB0921, forcingWeightB0922, forcingWeightB0923,
  forcingWeightB0924, forcingWeightB0925, forcingWeightB0926, forcingWeightB0927]

/-- The rows `896` to `927` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check28 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (896 + r)
      (forcingWeightAs28.getD r 0) (forcingWeightBs28.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0896
  · exact forcingWeight_check0897
  · exact forcingWeight_check0898
  · exact forcingWeight_check0899
  · exact forcingWeight_check0900
  · exact forcingWeight_check0901
  · exact forcingWeight_check0902
  · exact forcingWeight_check0903
  · exact forcingWeight_check0904
  · exact forcingWeight_check0905
  · exact forcingWeight_check0906
  · exact forcingWeight_check0907
  · exact forcingWeight_check0908
  · exact forcingWeight_check0909
  · exact forcingWeight_check0910
  · exact forcingWeight_check0911
  · exact forcingWeight_check0912
  · exact forcingWeight_check0913
  · exact forcingWeight_check0914
  · exact forcingWeight_check0915
  · exact forcingWeight_check0916
  · exact forcingWeight_check0917
  · exact forcingWeight_check0918
  · exact forcingWeight_check0919
  · exact forcingWeight_check0920
  · exact forcingWeight_check0921
  · exact forcingWeight_check0922
  · exact forcingWeight_check0923
  · exact forcingWeight_check0924
  · exact forcingWeight_check0925
  · exact forcingWeight_check0926
  · exact forcingWeight_check0927

end NavierStokes.Nonuniqueness.Exact.November
