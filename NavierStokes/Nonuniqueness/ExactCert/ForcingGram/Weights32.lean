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
# The weights of the rows `1024` to `1055` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1024` to `1055`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1024` to `forcingWeightA1055`, `forcingWeightB1024` to
  `forcingWeightB1055`: the stored numerators.
* `forcingWeight_check1024` to `forcingWeight_check1055`: the rows pass the test.
* `forcingWeightAs32`, `forcingWeightBs32`, `forcingWeights_check32`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1024`. Computed during
elaboration. -/
def forcingWeightA1024 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1024)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1024`. Computed during
elaboration. -/
def forcingWeightB1024 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1024)

/-- The stored weights of the row `1024` pass the kernel test. -/
theorem forcingWeight_check1024 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1024 forcingWeightA1024
      forcingWeightB1024 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1025`. Computed during
elaboration. -/
def forcingWeightA1025 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1025)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1025`. Computed during
elaboration. -/
def forcingWeightB1025 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1025)

/-- The stored weights of the row `1025` pass the kernel test. -/
theorem forcingWeight_check1025 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1025 forcingWeightA1025
      forcingWeightB1025 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1026`. Computed during
elaboration. -/
def forcingWeightA1026 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1026)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1026`. Computed during
elaboration. -/
def forcingWeightB1026 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1026)

/-- The stored weights of the row `1026` pass the kernel test. -/
theorem forcingWeight_check1026 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1026 forcingWeightA1026
      forcingWeightB1026 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1027`. Computed during
elaboration. -/
def forcingWeightA1027 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1027)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1027`. Computed during
elaboration. -/
def forcingWeightB1027 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1027)

/-- The stored weights of the row `1027` pass the kernel test. -/
theorem forcingWeight_check1027 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1027 forcingWeightA1027
      forcingWeightB1027 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1028`. Computed during
elaboration. -/
def forcingWeightA1028 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1028)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1028`. Computed during
elaboration. -/
def forcingWeightB1028 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1028)

/-- The stored weights of the row `1028` pass the kernel test. -/
theorem forcingWeight_check1028 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1028 forcingWeightA1028
      forcingWeightB1028 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1029`. Computed during
elaboration. -/
def forcingWeightA1029 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1029)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1029`. Computed during
elaboration. -/
def forcingWeightB1029 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1029)

/-- The stored weights of the row `1029` pass the kernel test. -/
theorem forcingWeight_check1029 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1029 forcingWeightA1029
      forcingWeightB1029 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1030`. Computed during
elaboration. -/
def forcingWeightA1030 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1030)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1030`. Computed during
elaboration. -/
def forcingWeightB1030 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1030)

/-- The stored weights of the row `1030` pass the kernel test. -/
theorem forcingWeight_check1030 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1030 forcingWeightA1030
      forcingWeightB1030 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1031`. Computed during
elaboration. -/
def forcingWeightA1031 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1031)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1031`. Computed during
elaboration. -/
def forcingWeightB1031 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1031)

/-- The stored weights of the row `1031` pass the kernel test. -/
theorem forcingWeight_check1031 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1031 forcingWeightA1031
      forcingWeightB1031 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1032`. Computed during
elaboration. -/
def forcingWeightA1032 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1032)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1032`. Computed during
elaboration. -/
def forcingWeightB1032 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1032)

/-- The stored weights of the row `1032` pass the kernel test. -/
theorem forcingWeight_check1032 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1032 forcingWeightA1032
      forcingWeightB1032 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1033`. Computed during
elaboration. -/
def forcingWeightA1033 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1033)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1033`. Computed during
elaboration. -/
def forcingWeightB1033 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1033)

/-- The stored weights of the row `1033` pass the kernel test. -/
theorem forcingWeight_check1033 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1033 forcingWeightA1033
      forcingWeightB1033 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1034`. Computed during
elaboration. -/
def forcingWeightA1034 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1034)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1034`. Computed during
elaboration. -/
def forcingWeightB1034 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1034)

/-- The stored weights of the row `1034` pass the kernel test. -/
theorem forcingWeight_check1034 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1034 forcingWeightA1034
      forcingWeightB1034 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1035`. Computed during
elaboration. -/
def forcingWeightA1035 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1035)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1035`. Computed during
elaboration. -/
def forcingWeightB1035 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1035)

/-- The stored weights of the row `1035` pass the kernel test. -/
theorem forcingWeight_check1035 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1035 forcingWeightA1035
      forcingWeightB1035 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1036`. Computed during
elaboration. -/
def forcingWeightA1036 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1036)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1036`. Computed during
elaboration. -/
def forcingWeightB1036 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1036)

/-- The stored weights of the row `1036` pass the kernel test. -/
theorem forcingWeight_check1036 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1036 forcingWeightA1036
      forcingWeightB1036 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1037`. Computed during
elaboration. -/
def forcingWeightA1037 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1037)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1037`. Computed during
elaboration. -/
def forcingWeightB1037 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1037)

/-- The stored weights of the row `1037` pass the kernel test. -/
theorem forcingWeight_check1037 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1037 forcingWeightA1037
      forcingWeightB1037 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1038`. Computed during
elaboration. -/
def forcingWeightA1038 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1038)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1038`. Computed during
elaboration. -/
def forcingWeightB1038 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1038)

/-- The stored weights of the row `1038` pass the kernel test. -/
theorem forcingWeight_check1038 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1038 forcingWeightA1038
      forcingWeightB1038 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1039`. Computed during
elaboration. -/
def forcingWeightA1039 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1039)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1039`. Computed during
elaboration. -/
def forcingWeightB1039 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1039)

/-- The stored weights of the row `1039` pass the kernel test. -/
theorem forcingWeight_check1039 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1039 forcingWeightA1039
      forcingWeightB1039 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1040`. Computed during
elaboration. -/
def forcingWeightA1040 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1040)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1040`. Computed during
elaboration. -/
def forcingWeightB1040 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1040)

/-- The stored weights of the row `1040` pass the kernel test. -/
theorem forcingWeight_check1040 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1040 forcingWeightA1040
      forcingWeightB1040 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1041`. Computed during
elaboration. -/
def forcingWeightA1041 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1041)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1041`. Computed during
elaboration. -/
def forcingWeightB1041 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1041)

/-- The stored weights of the row `1041` pass the kernel test. -/
theorem forcingWeight_check1041 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1041 forcingWeightA1041
      forcingWeightB1041 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1042`. Computed during
elaboration. -/
def forcingWeightA1042 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1042)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1042`. Computed during
elaboration. -/
def forcingWeightB1042 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1042)

/-- The stored weights of the row `1042` pass the kernel test. -/
theorem forcingWeight_check1042 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1042 forcingWeightA1042
      forcingWeightB1042 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1043`. Computed during
elaboration. -/
def forcingWeightA1043 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1043)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1043`. Computed during
elaboration. -/
def forcingWeightB1043 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1043)

/-- The stored weights of the row `1043` pass the kernel test. -/
theorem forcingWeight_check1043 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1043 forcingWeightA1043
      forcingWeightB1043 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1044`. Computed during
elaboration. -/
def forcingWeightA1044 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1044)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1044`. Computed during
elaboration. -/
def forcingWeightB1044 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1044)

/-- The stored weights of the row `1044` pass the kernel test. -/
theorem forcingWeight_check1044 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1044 forcingWeightA1044
      forcingWeightB1044 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1045`. Computed during
elaboration. -/
def forcingWeightA1045 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1045)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1045`. Computed during
elaboration. -/
def forcingWeightB1045 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1045)

/-- The stored weights of the row `1045` pass the kernel test. -/
theorem forcingWeight_check1045 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1045 forcingWeightA1045
      forcingWeightB1045 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1046`. Computed during
elaboration. -/
def forcingWeightA1046 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1046)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1046`. Computed during
elaboration. -/
def forcingWeightB1046 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1046)

/-- The stored weights of the row `1046` pass the kernel test. -/
theorem forcingWeight_check1046 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1046 forcingWeightA1046
      forcingWeightB1046 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1047`. Computed during
elaboration. -/
def forcingWeightA1047 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1047)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1047`. Computed during
elaboration. -/
def forcingWeightB1047 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1047)

/-- The stored weights of the row `1047` pass the kernel test. -/
theorem forcingWeight_check1047 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1047 forcingWeightA1047
      forcingWeightB1047 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1048`. Computed during
elaboration. -/
def forcingWeightA1048 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1048)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1048`. Computed during
elaboration. -/
def forcingWeightB1048 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1048)

/-- The stored weights of the row `1048` pass the kernel test. -/
theorem forcingWeight_check1048 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1048 forcingWeightA1048
      forcingWeightB1048 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1049`. Computed during
elaboration. -/
def forcingWeightA1049 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1049)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1049`. Computed during
elaboration. -/
def forcingWeightB1049 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1049)

/-- The stored weights of the row `1049` pass the kernel test. -/
theorem forcingWeight_check1049 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1049 forcingWeightA1049
      forcingWeightB1049 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1050`. Computed during
elaboration. -/
def forcingWeightA1050 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1050)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1050`. Computed during
elaboration. -/
def forcingWeightB1050 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1050)

/-- The stored weights of the row `1050` pass the kernel test. -/
theorem forcingWeight_check1050 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1050 forcingWeightA1050
      forcingWeightB1050 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1051`. Computed during
elaboration. -/
def forcingWeightA1051 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1051)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1051`. Computed during
elaboration. -/
def forcingWeightB1051 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1051)

/-- The stored weights of the row `1051` pass the kernel test. -/
theorem forcingWeight_check1051 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1051 forcingWeightA1051
      forcingWeightB1051 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1052`. Computed during
elaboration. -/
def forcingWeightA1052 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1052)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1052`. Computed during
elaboration. -/
def forcingWeightB1052 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1052)

/-- The stored weights of the row `1052` pass the kernel test. -/
theorem forcingWeight_check1052 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1052 forcingWeightA1052
      forcingWeightB1052 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1053`. Computed during
elaboration. -/
def forcingWeightA1053 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1053)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1053`. Computed during
elaboration. -/
def forcingWeightB1053 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1053)

/-- The stored weights of the row `1053` pass the kernel test. -/
theorem forcingWeight_check1053 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1053 forcingWeightA1053
      forcingWeightB1053 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1054`. Computed during
elaboration. -/
def forcingWeightA1054 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1054)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1054`. Computed during
elaboration. -/
def forcingWeightB1054 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1054)

/-- The stored weights of the row `1054` pass the kernel test. -/
theorem forcingWeight_check1054 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1054 forcingWeightA1054
      forcingWeightB1054 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1055`. Computed during
elaboration. -/
def forcingWeightA1055 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1055)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1055`. Computed during
elaboration. -/
def forcingWeightB1055 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1055)

/-- The stored weights of the row `1055` pass the kernel test. -/
theorem forcingWeight_check1055 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1055 forcingWeightA1055
      forcingWeightB1055 = true := by
  cega

/-- The stored numerators `a` of the rows `1024` to `1055`. -/
def forcingWeightAs32 : List ℕ := [
  forcingWeightA1024, forcingWeightA1025, forcingWeightA1026, forcingWeightA1027,
  forcingWeightA1028, forcingWeightA1029, forcingWeightA1030, forcingWeightA1031,
  forcingWeightA1032, forcingWeightA1033, forcingWeightA1034, forcingWeightA1035,
  forcingWeightA1036, forcingWeightA1037, forcingWeightA1038, forcingWeightA1039,
  forcingWeightA1040, forcingWeightA1041, forcingWeightA1042, forcingWeightA1043,
  forcingWeightA1044, forcingWeightA1045, forcingWeightA1046, forcingWeightA1047,
  forcingWeightA1048, forcingWeightA1049, forcingWeightA1050, forcingWeightA1051,
  forcingWeightA1052, forcingWeightA1053, forcingWeightA1054, forcingWeightA1055]

/-- The stored numerators `b` of the rows `1024` to `1055`. -/
def forcingWeightBs32 : List ℕ := [
  forcingWeightB1024, forcingWeightB1025, forcingWeightB1026, forcingWeightB1027,
  forcingWeightB1028, forcingWeightB1029, forcingWeightB1030, forcingWeightB1031,
  forcingWeightB1032, forcingWeightB1033, forcingWeightB1034, forcingWeightB1035,
  forcingWeightB1036, forcingWeightB1037, forcingWeightB1038, forcingWeightB1039,
  forcingWeightB1040, forcingWeightB1041, forcingWeightB1042, forcingWeightB1043,
  forcingWeightB1044, forcingWeightB1045, forcingWeightB1046, forcingWeightB1047,
  forcingWeightB1048, forcingWeightB1049, forcingWeightB1050, forcingWeightB1051,
  forcingWeightB1052, forcingWeightB1053, forcingWeightB1054, forcingWeightB1055]

/-- The rows `1024` to `1055` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check32 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1024 + r)
      (forcingWeightAs32.getD r 0) (forcingWeightBs32.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1024
  · exact forcingWeight_check1025
  · exact forcingWeight_check1026
  · exact forcingWeight_check1027
  · exact forcingWeight_check1028
  · exact forcingWeight_check1029
  · exact forcingWeight_check1030
  · exact forcingWeight_check1031
  · exact forcingWeight_check1032
  · exact forcingWeight_check1033
  · exact forcingWeight_check1034
  · exact forcingWeight_check1035
  · exact forcingWeight_check1036
  · exact forcingWeight_check1037
  · exact forcingWeight_check1038
  · exact forcingWeight_check1039
  · exact forcingWeight_check1040
  · exact forcingWeight_check1041
  · exact forcingWeight_check1042
  · exact forcingWeight_check1043
  · exact forcingWeight_check1044
  · exact forcingWeight_check1045
  · exact forcingWeight_check1046
  · exact forcingWeight_check1047
  · exact forcingWeight_check1048
  · exact forcingWeight_check1049
  · exact forcingWeight_check1050
  · exact forcingWeight_check1051
  · exact forcingWeight_check1052
  · exact forcingWeight_check1053
  · exact forcingWeight_check1054
  · exact forcingWeight_check1055

end NavierStokes.Nonuniqueness.Exact.November
