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
# The weights of the rows `1056` to `1087` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1056` to `1087`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1056` to `forcingWeightA1087`, `forcingWeightB1056` to
  `forcingWeightB1087`: the stored numerators.
* `forcingWeight_check1056` to `forcingWeight_check1087`: the rows pass the test.
* `forcingWeightAs33`, `forcingWeightBs33`, `forcingWeights_check33`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1056`. Computed during
elaboration. -/
def forcingWeightA1056 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1056)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1056`. Computed during
elaboration. -/
def forcingWeightB1056 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1056)

/-- The stored weights of the row `1056` pass the kernel test. -/
theorem forcingWeight_check1056 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1056 forcingWeightA1056
      forcingWeightB1056 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1057`. Computed during
elaboration. -/
def forcingWeightA1057 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1057)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1057`. Computed during
elaboration. -/
def forcingWeightB1057 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1057)

/-- The stored weights of the row `1057` pass the kernel test. -/
theorem forcingWeight_check1057 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1057 forcingWeightA1057
      forcingWeightB1057 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1058`. Computed during
elaboration. -/
def forcingWeightA1058 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1058)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1058`. Computed during
elaboration. -/
def forcingWeightB1058 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1058)

/-- The stored weights of the row `1058` pass the kernel test. -/
theorem forcingWeight_check1058 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1058 forcingWeightA1058
      forcingWeightB1058 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1059`. Computed during
elaboration. -/
def forcingWeightA1059 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1059)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1059`. Computed during
elaboration. -/
def forcingWeightB1059 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1059)

/-- The stored weights of the row `1059` pass the kernel test. -/
theorem forcingWeight_check1059 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1059 forcingWeightA1059
      forcingWeightB1059 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1060`. Computed during
elaboration. -/
def forcingWeightA1060 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1060)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1060`. Computed during
elaboration. -/
def forcingWeightB1060 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1060)

/-- The stored weights of the row `1060` pass the kernel test. -/
theorem forcingWeight_check1060 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1060 forcingWeightA1060
      forcingWeightB1060 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1061`. Computed during
elaboration. -/
def forcingWeightA1061 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1061)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1061`. Computed during
elaboration. -/
def forcingWeightB1061 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1061)

/-- The stored weights of the row `1061` pass the kernel test. -/
theorem forcingWeight_check1061 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1061 forcingWeightA1061
      forcingWeightB1061 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1062`. Computed during
elaboration. -/
def forcingWeightA1062 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1062)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1062`. Computed during
elaboration. -/
def forcingWeightB1062 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1062)

/-- The stored weights of the row `1062` pass the kernel test. -/
theorem forcingWeight_check1062 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1062 forcingWeightA1062
      forcingWeightB1062 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1063`. Computed during
elaboration. -/
def forcingWeightA1063 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1063)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1063`. Computed during
elaboration. -/
def forcingWeightB1063 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1063)

/-- The stored weights of the row `1063` pass the kernel test. -/
theorem forcingWeight_check1063 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1063 forcingWeightA1063
      forcingWeightB1063 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1064`. Computed during
elaboration. -/
def forcingWeightA1064 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1064)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1064`. Computed during
elaboration. -/
def forcingWeightB1064 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1064)

/-- The stored weights of the row `1064` pass the kernel test. -/
theorem forcingWeight_check1064 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1064 forcingWeightA1064
      forcingWeightB1064 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1065`. Computed during
elaboration. -/
def forcingWeightA1065 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1065)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1065`. Computed during
elaboration. -/
def forcingWeightB1065 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1065)

/-- The stored weights of the row `1065` pass the kernel test. -/
theorem forcingWeight_check1065 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1065 forcingWeightA1065
      forcingWeightB1065 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1066`. Computed during
elaboration. -/
def forcingWeightA1066 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1066)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1066`. Computed during
elaboration. -/
def forcingWeightB1066 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1066)

/-- The stored weights of the row `1066` pass the kernel test. -/
theorem forcingWeight_check1066 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1066 forcingWeightA1066
      forcingWeightB1066 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1067`. Computed during
elaboration. -/
def forcingWeightA1067 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1067)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1067`. Computed during
elaboration. -/
def forcingWeightB1067 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1067)

/-- The stored weights of the row `1067` pass the kernel test. -/
theorem forcingWeight_check1067 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1067 forcingWeightA1067
      forcingWeightB1067 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1068`. Computed during
elaboration. -/
def forcingWeightA1068 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1068)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1068`. Computed during
elaboration. -/
def forcingWeightB1068 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1068)

/-- The stored weights of the row `1068` pass the kernel test. -/
theorem forcingWeight_check1068 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1068 forcingWeightA1068
      forcingWeightB1068 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1069`. Computed during
elaboration. -/
def forcingWeightA1069 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1069)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1069`. Computed during
elaboration. -/
def forcingWeightB1069 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1069)

/-- The stored weights of the row `1069` pass the kernel test. -/
theorem forcingWeight_check1069 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1069 forcingWeightA1069
      forcingWeightB1069 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1070`. Computed during
elaboration. -/
def forcingWeightA1070 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1070)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1070`. Computed during
elaboration. -/
def forcingWeightB1070 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1070)

/-- The stored weights of the row `1070` pass the kernel test. -/
theorem forcingWeight_check1070 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1070 forcingWeightA1070
      forcingWeightB1070 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1071`. Computed during
elaboration. -/
def forcingWeightA1071 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1071)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1071`. Computed during
elaboration. -/
def forcingWeightB1071 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1071)

/-- The stored weights of the row `1071` pass the kernel test. -/
theorem forcingWeight_check1071 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1071 forcingWeightA1071
      forcingWeightB1071 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1072`. Computed during
elaboration. -/
def forcingWeightA1072 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1072)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1072`. Computed during
elaboration. -/
def forcingWeightB1072 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1072)

/-- The stored weights of the row `1072` pass the kernel test. -/
theorem forcingWeight_check1072 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1072 forcingWeightA1072
      forcingWeightB1072 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1073`. Computed during
elaboration. -/
def forcingWeightA1073 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1073)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1073`. Computed during
elaboration. -/
def forcingWeightB1073 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1073)

/-- The stored weights of the row `1073` pass the kernel test. -/
theorem forcingWeight_check1073 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1073 forcingWeightA1073
      forcingWeightB1073 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1074`. Computed during
elaboration. -/
def forcingWeightA1074 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1074)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1074`. Computed during
elaboration. -/
def forcingWeightB1074 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1074)

/-- The stored weights of the row `1074` pass the kernel test. -/
theorem forcingWeight_check1074 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1074 forcingWeightA1074
      forcingWeightB1074 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1075`. Computed during
elaboration. -/
def forcingWeightA1075 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1075)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1075`. Computed during
elaboration. -/
def forcingWeightB1075 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1075)

/-- The stored weights of the row `1075` pass the kernel test. -/
theorem forcingWeight_check1075 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1075 forcingWeightA1075
      forcingWeightB1075 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1076`. Computed during
elaboration. -/
def forcingWeightA1076 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1076)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1076`. Computed during
elaboration. -/
def forcingWeightB1076 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1076)

/-- The stored weights of the row `1076` pass the kernel test. -/
theorem forcingWeight_check1076 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1076 forcingWeightA1076
      forcingWeightB1076 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1077`. Computed during
elaboration. -/
def forcingWeightA1077 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1077)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1077`. Computed during
elaboration. -/
def forcingWeightB1077 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1077)

/-- The stored weights of the row `1077` pass the kernel test. -/
theorem forcingWeight_check1077 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1077 forcingWeightA1077
      forcingWeightB1077 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1078`. Computed during
elaboration. -/
def forcingWeightA1078 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1078)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1078`. Computed during
elaboration. -/
def forcingWeightB1078 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1078)

/-- The stored weights of the row `1078` pass the kernel test. -/
theorem forcingWeight_check1078 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1078 forcingWeightA1078
      forcingWeightB1078 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1079`. Computed during
elaboration. -/
def forcingWeightA1079 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1079)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1079`. Computed during
elaboration. -/
def forcingWeightB1079 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1079)

/-- The stored weights of the row `1079` pass the kernel test. -/
theorem forcingWeight_check1079 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1079 forcingWeightA1079
      forcingWeightB1079 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1080`. Computed during
elaboration. -/
def forcingWeightA1080 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1080)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1080`. Computed during
elaboration. -/
def forcingWeightB1080 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1080)

/-- The stored weights of the row `1080` pass the kernel test. -/
theorem forcingWeight_check1080 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1080 forcingWeightA1080
      forcingWeightB1080 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1081`. Computed during
elaboration. -/
def forcingWeightA1081 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1081)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1081`. Computed during
elaboration. -/
def forcingWeightB1081 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1081)

/-- The stored weights of the row `1081` pass the kernel test. -/
theorem forcingWeight_check1081 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1081 forcingWeightA1081
      forcingWeightB1081 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1082`. Computed during
elaboration. -/
def forcingWeightA1082 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1082)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1082`. Computed during
elaboration. -/
def forcingWeightB1082 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1082)

/-- The stored weights of the row `1082` pass the kernel test. -/
theorem forcingWeight_check1082 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1082 forcingWeightA1082
      forcingWeightB1082 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1083`. Computed during
elaboration. -/
def forcingWeightA1083 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1083)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1083`. Computed during
elaboration. -/
def forcingWeightB1083 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1083)

/-- The stored weights of the row `1083` pass the kernel test. -/
theorem forcingWeight_check1083 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1083 forcingWeightA1083
      forcingWeightB1083 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1084`. Computed during
elaboration. -/
def forcingWeightA1084 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1084)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1084`. Computed during
elaboration. -/
def forcingWeightB1084 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1084)

/-- The stored weights of the row `1084` pass the kernel test. -/
theorem forcingWeight_check1084 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1084 forcingWeightA1084
      forcingWeightB1084 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1085`. Computed during
elaboration. -/
def forcingWeightA1085 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1085)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1085`. Computed during
elaboration. -/
def forcingWeightB1085 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1085)

/-- The stored weights of the row `1085` pass the kernel test. -/
theorem forcingWeight_check1085 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1085 forcingWeightA1085
      forcingWeightB1085 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1086`. Computed during
elaboration. -/
def forcingWeightA1086 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1086)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1086`. Computed during
elaboration. -/
def forcingWeightB1086 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1086)

/-- The stored weights of the row `1086` pass the kernel test. -/
theorem forcingWeight_check1086 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1086 forcingWeightA1086
      forcingWeightB1086 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1087`. Computed during
elaboration. -/
def forcingWeightA1087 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1087)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1087`. Computed during
elaboration. -/
def forcingWeightB1087 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1087)

/-- The stored weights of the row `1087` pass the kernel test. -/
theorem forcingWeight_check1087 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1087 forcingWeightA1087
      forcingWeightB1087 = true := by
  cega

/-- The stored numerators `a` of the rows `1056` to `1087`. -/
def forcingWeightAs33 : List ℕ := [
  forcingWeightA1056, forcingWeightA1057, forcingWeightA1058, forcingWeightA1059,
  forcingWeightA1060, forcingWeightA1061, forcingWeightA1062, forcingWeightA1063,
  forcingWeightA1064, forcingWeightA1065, forcingWeightA1066, forcingWeightA1067,
  forcingWeightA1068, forcingWeightA1069, forcingWeightA1070, forcingWeightA1071,
  forcingWeightA1072, forcingWeightA1073, forcingWeightA1074, forcingWeightA1075,
  forcingWeightA1076, forcingWeightA1077, forcingWeightA1078, forcingWeightA1079,
  forcingWeightA1080, forcingWeightA1081, forcingWeightA1082, forcingWeightA1083,
  forcingWeightA1084, forcingWeightA1085, forcingWeightA1086, forcingWeightA1087]

/-- The stored numerators `b` of the rows `1056` to `1087`. -/
def forcingWeightBs33 : List ℕ := [
  forcingWeightB1056, forcingWeightB1057, forcingWeightB1058, forcingWeightB1059,
  forcingWeightB1060, forcingWeightB1061, forcingWeightB1062, forcingWeightB1063,
  forcingWeightB1064, forcingWeightB1065, forcingWeightB1066, forcingWeightB1067,
  forcingWeightB1068, forcingWeightB1069, forcingWeightB1070, forcingWeightB1071,
  forcingWeightB1072, forcingWeightB1073, forcingWeightB1074, forcingWeightB1075,
  forcingWeightB1076, forcingWeightB1077, forcingWeightB1078, forcingWeightB1079,
  forcingWeightB1080, forcingWeightB1081, forcingWeightB1082, forcingWeightB1083,
  forcingWeightB1084, forcingWeightB1085, forcingWeightB1086, forcingWeightB1087]

/-- The rows `1056` to `1087` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check33 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1056 + r)
      (forcingWeightAs33.getD r 0) (forcingWeightBs33.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1056
  · exact forcingWeight_check1057
  · exact forcingWeight_check1058
  · exact forcingWeight_check1059
  · exact forcingWeight_check1060
  · exact forcingWeight_check1061
  · exact forcingWeight_check1062
  · exact forcingWeight_check1063
  · exact forcingWeight_check1064
  · exact forcingWeight_check1065
  · exact forcingWeight_check1066
  · exact forcingWeight_check1067
  · exact forcingWeight_check1068
  · exact forcingWeight_check1069
  · exact forcingWeight_check1070
  · exact forcingWeight_check1071
  · exact forcingWeight_check1072
  · exact forcingWeight_check1073
  · exact forcingWeight_check1074
  · exact forcingWeight_check1075
  · exact forcingWeight_check1076
  · exact forcingWeight_check1077
  · exact forcingWeight_check1078
  · exact forcingWeight_check1079
  · exact forcingWeight_check1080
  · exact forcingWeight_check1081
  · exact forcingWeight_check1082
  · exact forcingWeight_check1083
  · exact forcingWeight_check1084
  · exact forcingWeight_check1085
  · exact forcingWeight_check1086
  · exact forcingWeight_check1087

end NavierStokes.Nonuniqueness.Exact.November
