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
# The weights of the rows `1088` to `1119` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1088` to `1119`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1088` to `forcingWeightA1119`, `forcingWeightB1088` to
  `forcingWeightB1119`: the stored numerators.
* `forcingWeight_check1088` to `forcingWeight_check1119`: the rows pass the test.
* `forcingWeightAs34`, `forcingWeightBs34`, `forcingWeights_check34`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1088`. Computed during
elaboration. -/
def forcingWeightA1088 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1088)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1088`. Computed during
elaboration. -/
def forcingWeightB1088 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1088)

/-- The stored weights of the row `1088` pass the kernel test. -/
theorem forcingWeight_check1088 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1088 forcingWeightA1088
      forcingWeightB1088 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1089`. Computed during
elaboration. -/
def forcingWeightA1089 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1089)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1089`. Computed during
elaboration. -/
def forcingWeightB1089 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1089)

/-- The stored weights of the row `1089` pass the kernel test. -/
theorem forcingWeight_check1089 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1089 forcingWeightA1089
      forcingWeightB1089 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1090`. Computed during
elaboration. -/
def forcingWeightA1090 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1090)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1090`. Computed during
elaboration. -/
def forcingWeightB1090 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1090)

/-- The stored weights of the row `1090` pass the kernel test. -/
theorem forcingWeight_check1090 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1090 forcingWeightA1090
      forcingWeightB1090 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1091`. Computed during
elaboration. -/
def forcingWeightA1091 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1091)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1091`. Computed during
elaboration. -/
def forcingWeightB1091 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1091)

/-- The stored weights of the row `1091` pass the kernel test. -/
theorem forcingWeight_check1091 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1091 forcingWeightA1091
      forcingWeightB1091 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1092`. Computed during
elaboration. -/
def forcingWeightA1092 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1092)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1092`. Computed during
elaboration. -/
def forcingWeightB1092 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1092)

/-- The stored weights of the row `1092` pass the kernel test. -/
theorem forcingWeight_check1092 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1092 forcingWeightA1092
      forcingWeightB1092 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1093`. Computed during
elaboration. -/
def forcingWeightA1093 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1093)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1093`. Computed during
elaboration. -/
def forcingWeightB1093 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1093)

/-- The stored weights of the row `1093` pass the kernel test. -/
theorem forcingWeight_check1093 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1093 forcingWeightA1093
      forcingWeightB1093 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1094`. Computed during
elaboration. -/
def forcingWeightA1094 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1094)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1094`. Computed during
elaboration. -/
def forcingWeightB1094 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1094)

/-- The stored weights of the row `1094` pass the kernel test. -/
theorem forcingWeight_check1094 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1094 forcingWeightA1094
      forcingWeightB1094 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1095`. Computed during
elaboration. -/
def forcingWeightA1095 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1095)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1095`. Computed during
elaboration. -/
def forcingWeightB1095 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1095)

/-- The stored weights of the row `1095` pass the kernel test. -/
theorem forcingWeight_check1095 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1095 forcingWeightA1095
      forcingWeightB1095 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1096`. Computed during
elaboration. -/
def forcingWeightA1096 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1096)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1096`. Computed during
elaboration. -/
def forcingWeightB1096 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1096)

/-- The stored weights of the row `1096` pass the kernel test. -/
theorem forcingWeight_check1096 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1096 forcingWeightA1096
      forcingWeightB1096 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1097`. Computed during
elaboration. -/
def forcingWeightA1097 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1097)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1097`. Computed during
elaboration. -/
def forcingWeightB1097 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1097)

/-- The stored weights of the row `1097` pass the kernel test. -/
theorem forcingWeight_check1097 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1097 forcingWeightA1097
      forcingWeightB1097 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1098`. Computed during
elaboration. -/
def forcingWeightA1098 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1098)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1098`. Computed during
elaboration. -/
def forcingWeightB1098 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1098)

/-- The stored weights of the row `1098` pass the kernel test. -/
theorem forcingWeight_check1098 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1098 forcingWeightA1098
      forcingWeightB1098 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1099`. Computed during
elaboration. -/
def forcingWeightA1099 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1099)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1099`. Computed during
elaboration. -/
def forcingWeightB1099 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1099)

/-- The stored weights of the row `1099` pass the kernel test. -/
theorem forcingWeight_check1099 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1099 forcingWeightA1099
      forcingWeightB1099 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1100`. Computed during
elaboration. -/
def forcingWeightA1100 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1100)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1100`. Computed during
elaboration. -/
def forcingWeightB1100 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1100)

/-- The stored weights of the row `1100` pass the kernel test. -/
theorem forcingWeight_check1100 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1100 forcingWeightA1100
      forcingWeightB1100 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1101`. Computed during
elaboration. -/
def forcingWeightA1101 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1101)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1101`. Computed during
elaboration. -/
def forcingWeightB1101 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1101)

/-- The stored weights of the row `1101` pass the kernel test. -/
theorem forcingWeight_check1101 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1101 forcingWeightA1101
      forcingWeightB1101 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1102`. Computed during
elaboration. -/
def forcingWeightA1102 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1102)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1102`. Computed during
elaboration. -/
def forcingWeightB1102 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1102)

/-- The stored weights of the row `1102` pass the kernel test. -/
theorem forcingWeight_check1102 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1102 forcingWeightA1102
      forcingWeightB1102 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1103`. Computed during
elaboration. -/
def forcingWeightA1103 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1103)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1103`. Computed during
elaboration. -/
def forcingWeightB1103 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1103)

/-- The stored weights of the row `1103` pass the kernel test. -/
theorem forcingWeight_check1103 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1103 forcingWeightA1103
      forcingWeightB1103 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1104`. Computed during
elaboration. -/
def forcingWeightA1104 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1104)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1104`. Computed during
elaboration. -/
def forcingWeightB1104 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1104)

/-- The stored weights of the row `1104` pass the kernel test. -/
theorem forcingWeight_check1104 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1104 forcingWeightA1104
      forcingWeightB1104 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1105`. Computed during
elaboration. -/
def forcingWeightA1105 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1105)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1105`. Computed during
elaboration. -/
def forcingWeightB1105 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1105)

/-- The stored weights of the row `1105` pass the kernel test. -/
theorem forcingWeight_check1105 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1105 forcingWeightA1105
      forcingWeightB1105 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1106`. Computed during
elaboration. -/
def forcingWeightA1106 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1106)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1106`. Computed during
elaboration. -/
def forcingWeightB1106 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1106)

/-- The stored weights of the row `1106` pass the kernel test. -/
theorem forcingWeight_check1106 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1106 forcingWeightA1106
      forcingWeightB1106 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1107`. Computed during
elaboration. -/
def forcingWeightA1107 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1107)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1107`. Computed during
elaboration. -/
def forcingWeightB1107 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1107)

/-- The stored weights of the row `1107` pass the kernel test. -/
theorem forcingWeight_check1107 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1107 forcingWeightA1107
      forcingWeightB1107 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1108`. Computed during
elaboration. -/
def forcingWeightA1108 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1108)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1108`. Computed during
elaboration. -/
def forcingWeightB1108 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1108)

/-- The stored weights of the row `1108` pass the kernel test. -/
theorem forcingWeight_check1108 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1108 forcingWeightA1108
      forcingWeightB1108 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1109`. Computed during
elaboration. -/
def forcingWeightA1109 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1109)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1109`. Computed during
elaboration. -/
def forcingWeightB1109 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1109)

/-- The stored weights of the row `1109` pass the kernel test. -/
theorem forcingWeight_check1109 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1109 forcingWeightA1109
      forcingWeightB1109 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1110`. Computed during
elaboration. -/
def forcingWeightA1110 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1110)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1110`. Computed during
elaboration. -/
def forcingWeightB1110 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1110)

/-- The stored weights of the row `1110` pass the kernel test. -/
theorem forcingWeight_check1110 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1110 forcingWeightA1110
      forcingWeightB1110 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1111`. Computed during
elaboration. -/
def forcingWeightA1111 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1111)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1111`. Computed during
elaboration. -/
def forcingWeightB1111 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1111)

/-- The stored weights of the row `1111` pass the kernel test. -/
theorem forcingWeight_check1111 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1111 forcingWeightA1111
      forcingWeightB1111 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1112`. Computed during
elaboration. -/
def forcingWeightA1112 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1112)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1112`. Computed during
elaboration. -/
def forcingWeightB1112 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1112)

/-- The stored weights of the row `1112` pass the kernel test. -/
theorem forcingWeight_check1112 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1112 forcingWeightA1112
      forcingWeightB1112 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1113`. Computed during
elaboration. -/
def forcingWeightA1113 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1113)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1113`. Computed during
elaboration. -/
def forcingWeightB1113 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1113)

/-- The stored weights of the row `1113` pass the kernel test. -/
theorem forcingWeight_check1113 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1113 forcingWeightA1113
      forcingWeightB1113 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1114`. Computed during
elaboration. -/
def forcingWeightA1114 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1114)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1114`. Computed during
elaboration. -/
def forcingWeightB1114 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1114)

/-- The stored weights of the row `1114` pass the kernel test. -/
theorem forcingWeight_check1114 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1114 forcingWeightA1114
      forcingWeightB1114 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1115`. Computed during
elaboration. -/
def forcingWeightA1115 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1115)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1115`. Computed during
elaboration. -/
def forcingWeightB1115 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1115)

/-- The stored weights of the row `1115` pass the kernel test. -/
theorem forcingWeight_check1115 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1115 forcingWeightA1115
      forcingWeightB1115 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1116`. Computed during
elaboration. -/
def forcingWeightA1116 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1116)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1116`. Computed during
elaboration. -/
def forcingWeightB1116 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1116)

/-- The stored weights of the row `1116` pass the kernel test. -/
theorem forcingWeight_check1116 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1116 forcingWeightA1116
      forcingWeightB1116 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1117`. Computed during
elaboration. -/
def forcingWeightA1117 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1117)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1117`. Computed during
elaboration. -/
def forcingWeightB1117 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1117)

/-- The stored weights of the row `1117` pass the kernel test. -/
theorem forcingWeight_check1117 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1117 forcingWeightA1117
      forcingWeightB1117 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1118`. Computed during
elaboration. -/
def forcingWeightA1118 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1118)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1118`. Computed during
elaboration. -/
def forcingWeightB1118 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1118)

/-- The stored weights of the row `1118` pass the kernel test. -/
theorem forcingWeight_check1118 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1118 forcingWeightA1118
      forcingWeightB1118 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1119`. Computed during
elaboration. -/
def forcingWeightA1119 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1119)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1119`. Computed during
elaboration. -/
def forcingWeightB1119 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1119)

/-- The stored weights of the row `1119` pass the kernel test. -/
theorem forcingWeight_check1119 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1119 forcingWeightA1119
      forcingWeightB1119 = true := by
  cega

/-- The stored numerators `a` of the rows `1088` to `1119`. -/
def forcingWeightAs34 : List ℕ := [
  forcingWeightA1088, forcingWeightA1089, forcingWeightA1090, forcingWeightA1091,
  forcingWeightA1092, forcingWeightA1093, forcingWeightA1094, forcingWeightA1095,
  forcingWeightA1096, forcingWeightA1097, forcingWeightA1098, forcingWeightA1099,
  forcingWeightA1100, forcingWeightA1101, forcingWeightA1102, forcingWeightA1103,
  forcingWeightA1104, forcingWeightA1105, forcingWeightA1106, forcingWeightA1107,
  forcingWeightA1108, forcingWeightA1109, forcingWeightA1110, forcingWeightA1111,
  forcingWeightA1112, forcingWeightA1113, forcingWeightA1114, forcingWeightA1115,
  forcingWeightA1116, forcingWeightA1117, forcingWeightA1118, forcingWeightA1119]

/-- The stored numerators `b` of the rows `1088` to `1119`. -/
def forcingWeightBs34 : List ℕ := [
  forcingWeightB1088, forcingWeightB1089, forcingWeightB1090, forcingWeightB1091,
  forcingWeightB1092, forcingWeightB1093, forcingWeightB1094, forcingWeightB1095,
  forcingWeightB1096, forcingWeightB1097, forcingWeightB1098, forcingWeightB1099,
  forcingWeightB1100, forcingWeightB1101, forcingWeightB1102, forcingWeightB1103,
  forcingWeightB1104, forcingWeightB1105, forcingWeightB1106, forcingWeightB1107,
  forcingWeightB1108, forcingWeightB1109, forcingWeightB1110, forcingWeightB1111,
  forcingWeightB1112, forcingWeightB1113, forcingWeightB1114, forcingWeightB1115,
  forcingWeightB1116, forcingWeightB1117, forcingWeightB1118, forcingWeightB1119]

/-- The rows `1088` to `1119` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check34 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1088 + r)
      (forcingWeightAs34.getD r 0) (forcingWeightBs34.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1088
  · exact forcingWeight_check1089
  · exact forcingWeight_check1090
  · exact forcingWeight_check1091
  · exact forcingWeight_check1092
  · exact forcingWeight_check1093
  · exact forcingWeight_check1094
  · exact forcingWeight_check1095
  · exact forcingWeight_check1096
  · exact forcingWeight_check1097
  · exact forcingWeight_check1098
  · exact forcingWeight_check1099
  · exact forcingWeight_check1100
  · exact forcingWeight_check1101
  · exact forcingWeight_check1102
  · exact forcingWeight_check1103
  · exact forcingWeight_check1104
  · exact forcingWeight_check1105
  · exact forcingWeight_check1106
  · exact forcingWeight_check1107
  · exact forcingWeight_check1108
  · exact forcingWeight_check1109
  · exact forcingWeight_check1110
  · exact forcingWeight_check1111
  · exact forcingWeight_check1112
  · exact forcingWeight_check1113
  · exact forcingWeight_check1114
  · exact forcingWeight_check1115
  · exact forcingWeight_check1116
  · exact forcingWeight_check1117
  · exact forcingWeight_check1118
  · exact forcingWeight_check1119

end NavierStokes.Nonuniqueness.Exact.November
