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
# The weights of the rows `928` to `959` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `928` to `959`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0928` to `forcingWeightA0959`, `forcingWeightB0928` to
  `forcingWeightB0959`: the stored numerators.
* `forcingWeight_check0928` to `forcingWeight_check0959`: the rows pass the test.
* `forcingWeightAs29`, `forcingWeightBs29`, `forcingWeights_check29`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `928`. Computed during
elaboration. -/
def forcingWeightA0928 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 928)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `928`. Computed during
elaboration. -/
def forcingWeightB0928 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 928)

/-- The stored weights of the row `928` pass the kernel test. -/
theorem forcingWeight_check0928 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 928 forcingWeightA0928
      forcingWeightB0928 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `929`. Computed during
elaboration. -/
def forcingWeightA0929 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 929)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `929`. Computed during
elaboration. -/
def forcingWeightB0929 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 929)

/-- The stored weights of the row `929` pass the kernel test. -/
theorem forcingWeight_check0929 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 929 forcingWeightA0929
      forcingWeightB0929 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `930`. Computed during
elaboration. -/
def forcingWeightA0930 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 930)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `930`. Computed during
elaboration. -/
def forcingWeightB0930 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 930)

/-- The stored weights of the row `930` pass the kernel test. -/
theorem forcingWeight_check0930 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 930 forcingWeightA0930
      forcingWeightB0930 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `931`. Computed during
elaboration. -/
def forcingWeightA0931 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 931)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `931`. Computed during
elaboration. -/
def forcingWeightB0931 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 931)

/-- The stored weights of the row `931` pass the kernel test. -/
theorem forcingWeight_check0931 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 931 forcingWeightA0931
      forcingWeightB0931 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `932`. Computed during
elaboration. -/
def forcingWeightA0932 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 932)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `932`. Computed during
elaboration. -/
def forcingWeightB0932 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 932)

/-- The stored weights of the row `932` pass the kernel test. -/
theorem forcingWeight_check0932 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 932 forcingWeightA0932
      forcingWeightB0932 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `933`. Computed during
elaboration. -/
def forcingWeightA0933 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 933)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `933`. Computed during
elaboration. -/
def forcingWeightB0933 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 933)

/-- The stored weights of the row `933` pass the kernel test. -/
theorem forcingWeight_check0933 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 933 forcingWeightA0933
      forcingWeightB0933 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `934`. Computed during
elaboration. -/
def forcingWeightA0934 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 934)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `934`. Computed during
elaboration. -/
def forcingWeightB0934 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 934)

/-- The stored weights of the row `934` pass the kernel test. -/
theorem forcingWeight_check0934 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 934 forcingWeightA0934
      forcingWeightB0934 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `935`. Computed during
elaboration. -/
def forcingWeightA0935 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 935)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `935`. Computed during
elaboration. -/
def forcingWeightB0935 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 935)

/-- The stored weights of the row `935` pass the kernel test. -/
theorem forcingWeight_check0935 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 935 forcingWeightA0935
      forcingWeightB0935 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `936`. Computed during
elaboration. -/
def forcingWeightA0936 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 936)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `936`. Computed during
elaboration. -/
def forcingWeightB0936 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 936)

/-- The stored weights of the row `936` pass the kernel test. -/
theorem forcingWeight_check0936 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 936 forcingWeightA0936
      forcingWeightB0936 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `937`. Computed during
elaboration. -/
def forcingWeightA0937 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 937)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `937`. Computed during
elaboration. -/
def forcingWeightB0937 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 937)

/-- The stored weights of the row `937` pass the kernel test. -/
theorem forcingWeight_check0937 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 937 forcingWeightA0937
      forcingWeightB0937 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `938`. Computed during
elaboration. -/
def forcingWeightA0938 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 938)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `938`. Computed during
elaboration. -/
def forcingWeightB0938 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 938)

/-- The stored weights of the row `938` pass the kernel test. -/
theorem forcingWeight_check0938 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 938 forcingWeightA0938
      forcingWeightB0938 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `939`. Computed during
elaboration. -/
def forcingWeightA0939 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 939)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `939`. Computed during
elaboration. -/
def forcingWeightB0939 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 939)

/-- The stored weights of the row `939` pass the kernel test. -/
theorem forcingWeight_check0939 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 939 forcingWeightA0939
      forcingWeightB0939 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `940`. Computed during
elaboration. -/
def forcingWeightA0940 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 940)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `940`. Computed during
elaboration. -/
def forcingWeightB0940 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 940)

/-- The stored weights of the row `940` pass the kernel test. -/
theorem forcingWeight_check0940 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 940 forcingWeightA0940
      forcingWeightB0940 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `941`. Computed during
elaboration. -/
def forcingWeightA0941 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 941)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `941`. Computed during
elaboration. -/
def forcingWeightB0941 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 941)

/-- The stored weights of the row `941` pass the kernel test. -/
theorem forcingWeight_check0941 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 941 forcingWeightA0941
      forcingWeightB0941 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `942`. Computed during
elaboration. -/
def forcingWeightA0942 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 942)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `942`. Computed during
elaboration. -/
def forcingWeightB0942 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 942)

/-- The stored weights of the row `942` pass the kernel test. -/
theorem forcingWeight_check0942 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 942 forcingWeightA0942
      forcingWeightB0942 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `943`. Computed during
elaboration. -/
def forcingWeightA0943 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 943)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `943`. Computed during
elaboration. -/
def forcingWeightB0943 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 943)

/-- The stored weights of the row `943` pass the kernel test. -/
theorem forcingWeight_check0943 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 943 forcingWeightA0943
      forcingWeightB0943 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `944`. Computed during
elaboration. -/
def forcingWeightA0944 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 944)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `944`. Computed during
elaboration. -/
def forcingWeightB0944 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 944)

/-- The stored weights of the row `944` pass the kernel test. -/
theorem forcingWeight_check0944 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 944 forcingWeightA0944
      forcingWeightB0944 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `945`. Computed during
elaboration. -/
def forcingWeightA0945 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 945)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `945`. Computed during
elaboration. -/
def forcingWeightB0945 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 945)

/-- The stored weights of the row `945` pass the kernel test. -/
theorem forcingWeight_check0945 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 945 forcingWeightA0945
      forcingWeightB0945 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `946`. Computed during
elaboration. -/
def forcingWeightA0946 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 946)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `946`. Computed during
elaboration. -/
def forcingWeightB0946 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 946)

/-- The stored weights of the row `946` pass the kernel test. -/
theorem forcingWeight_check0946 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 946 forcingWeightA0946
      forcingWeightB0946 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `947`. Computed during
elaboration. -/
def forcingWeightA0947 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 947)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `947`. Computed during
elaboration. -/
def forcingWeightB0947 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 947)

/-- The stored weights of the row `947` pass the kernel test. -/
theorem forcingWeight_check0947 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 947 forcingWeightA0947
      forcingWeightB0947 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `948`. Computed during
elaboration. -/
def forcingWeightA0948 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 948)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `948`. Computed during
elaboration. -/
def forcingWeightB0948 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 948)

/-- The stored weights of the row `948` pass the kernel test. -/
theorem forcingWeight_check0948 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 948 forcingWeightA0948
      forcingWeightB0948 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `949`. Computed during
elaboration. -/
def forcingWeightA0949 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 949)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `949`. Computed during
elaboration. -/
def forcingWeightB0949 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 949)

/-- The stored weights of the row `949` pass the kernel test. -/
theorem forcingWeight_check0949 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 949 forcingWeightA0949
      forcingWeightB0949 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `950`. Computed during
elaboration. -/
def forcingWeightA0950 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 950)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `950`. Computed during
elaboration. -/
def forcingWeightB0950 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 950)

/-- The stored weights of the row `950` pass the kernel test. -/
theorem forcingWeight_check0950 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 950 forcingWeightA0950
      forcingWeightB0950 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `951`. Computed during
elaboration. -/
def forcingWeightA0951 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 951)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `951`. Computed during
elaboration. -/
def forcingWeightB0951 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 951)

/-- The stored weights of the row `951` pass the kernel test. -/
theorem forcingWeight_check0951 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 951 forcingWeightA0951
      forcingWeightB0951 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `952`. Computed during
elaboration. -/
def forcingWeightA0952 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 952)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `952`. Computed during
elaboration. -/
def forcingWeightB0952 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 952)

/-- The stored weights of the row `952` pass the kernel test. -/
theorem forcingWeight_check0952 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 952 forcingWeightA0952
      forcingWeightB0952 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `953`. Computed during
elaboration. -/
def forcingWeightA0953 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 953)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `953`. Computed during
elaboration. -/
def forcingWeightB0953 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 953)

/-- The stored weights of the row `953` pass the kernel test. -/
theorem forcingWeight_check0953 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 953 forcingWeightA0953
      forcingWeightB0953 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `954`. Computed during
elaboration. -/
def forcingWeightA0954 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 954)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `954`. Computed during
elaboration. -/
def forcingWeightB0954 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 954)

/-- The stored weights of the row `954` pass the kernel test. -/
theorem forcingWeight_check0954 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 954 forcingWeightA0954
      forcingWeightB0954 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `955`. Computed during
elaboration. -/
def forcingWeightA0955 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 955)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `955`. Computed during
elaboration. -/
def forcingWeightB0955 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 955)

/-- The stored weights of the row `955` pass the kernel test. -/
theorem forcingWeight_check0955 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 955 forcingWeightA0955
      forcingWeightB0955 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `956`. Computed during
elaboration. -/
def forcingWeightA0956 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 956)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `956`. Computed during
elaboration. -/
def forcingWeightB0956 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 956)

/-- The stored weights of the row `956` pass the kernel test. -/
theorem forcingWeight_check0956 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 956 forcingWeightA0956
      forcingWeightB0956 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `957`. Computed during
elaboration. -/
def forcingWeightA0957 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 957)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `957`. Computed during
elaboration. -/
def forcingWeightB0957 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 957)

/-- The stored weights of the row `957` pass the kernel test. -/
theorem forcingWeight_check0957 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 957 forcingWeightA0957
      forcingWeightB0957 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `958`. Computed during
elaboration. -/
def forcingWeightA0958 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 958)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `958`. Computed during
elaboration. -/
def forcingWeightB0958 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 958)

/-- The stored weights of the row `958` pass the kernel test. -/
theorem forcingWeight_check0958 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 958 forcingWeightA0958
      forcingWeightB0958 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `959`. Computed during
elaboration. -/
def forcingWeightA0959 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 959)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `959`. Computed during
elaboration. -/
def forcingWeightB0959 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 959)

/-- The stored weights of the row `959` pass the kernel test. -/
theorem forcingWeight_check0959 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 959 forcingWeightA0959
      forcingWeightB0959 = true := by
  cega

/-- The stored numerators `a` of the rows `928` to `959`. -/
def forcingWeightAs29 : List ℕ := [
  forcingWeightA0928, forcingWeightA0929, forcingWeightA0930, forcingWeightA0931,
  forcingWeightA0932, forcingWeightA0933, forcingWeightA0934, forcingWeightA0935,
  forcingWeightA0936, forcingWeightA0937, forcingWeightA0938, forcingWeightA0939,
  forcingWeightA0940, forcingWeightA0941, forcingWeightA0942, forcingWeightA0943,
  forcingWeightA0944, forcingWeightA0945, forcingWeightA0946, forcingWeightA0947,
  forcingWeightA0948, forcingWeightA0949, forcingWeightA0950, forcingWeightA0951,
  forcingWeightA0952, forcingWeightA0953, forcingWeightA0954, forcingWeightA0955,
  forcingWeightA0956, forcingWeightA0957, forcingWeightA0958, forcingWeightA0959]

/-- The stored numerators `b` of the rows `928` to `959`. -/
def forcingWeightBs29 : List ℕ := [
  forcingWeightB0928, forcingWeightB0929, forcingWeightB0930, forcingWeightB0931,
  forcingWeightB0932, forcingWeightB0933, forcingWeightB0934, forcingWeightB0935,
  forcingWeightB0936, forcingWeightB0937, forcingWeightB0938, forcingWeightB0939,
  forcingWeightB0940, forcingWeightB0941, forcingWeightB0942, forcingWeightB0943,
  forcingWeightB0944, forcingWeightB0945, forcingWeightB0946, forcingWeightB0947,
  forcingWeightB0948, forcingWeightB0949, forcingWeightB0950, forcingWeightB0951,
  forcingWeightB0952, forcingWeightB0953, forcingWeightB0954, forcingWeightB0955,
  forcingWeightB0956, forcingWeightB0957, forcingWeightB0958, forcingWeightB0959]

/-- The rows `928` to `959` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check29 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (928 + r)
      (forcingWeightAs29.getD r 0) (forcingWeightBs29.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0928
  · exact forcingWeight_check0929
  · exact forcingWeight_check0930
  · exact forcingWeight_check0931
  · exact forcingWeight_check0932
  · exact forcingWeight_check0933
  · exact forcingWeight_check0934
  · exact forcingWeight_check0935
  · exact forcingWeight_check0936
  · exact forcingWeight_check0937
  · exact forcingWeight_check0938
  · exact forcingWeight_check0939
  · exact forcingWeight_check0940
  · exact forcingWeight_check0941
  · exact forcingWeight_check0942
  · exact forcingWeight_check0943
  · exact forcingWeight_check0944
  · exact forcingWeight_check0945
  · exact forcingWeight_check0946
  · exact forcingWeight_check0947
  · exact forcingWeight_check0948
  · exact forcingWeight_check0949
  · exact forcingWeight_check0950
  · exact forcingWeight_check0951
  · exact forcingWeight_check0952
  · exact forcingWeight_check0953
  · exact forcingWeight_check0954
  · exact forcingWeight_check0955
  · exact forcingWeight_check0956
  · exact forcingWeight_check0957
  · exact forcingWeight_check0958
  · exact forcingWeight_check0959

end NavierStokes.Nonuniqueness.Exact.November
