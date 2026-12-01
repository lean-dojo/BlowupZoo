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
# The weights of the rows `1120` to `1151` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1120` to `1151`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1120` to `forcingWeightA1151`, `forcingWeightB1120` to
  `forcingWeightB1151`: the stored numerators.
* `forcingWeight_check1120` to `forcingWeight_check1151`: the rows pass the test.
* `forcingWeightAs35`, `forcingWeightBs35`, `forcingWeights_check35`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1120`. Computed during
elaboration. -/
def forcingWeightA1120 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1120)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1120`. Computed during
elaboration. -/
def forcingWeightB1120 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1120)

/-- The stored weights of the row `1120` pass the kernel test. -/
theorem forcingWeight_check1120 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1120 forcingWeightA1120
      forcingWeightB1120 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1121`. Computed during
elaboration. -/
def forcingWeightA1121 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1121)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1121`. Computed during
elaboration. -/
def forcingWeightB1121 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1121)

/-- The stored weights of the row `1121` pass the kernel test. -/
theorem forcingWeight_check1121 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1121 forcingWeightA1121
      forcingWeightB1121 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1122`. Computed during
elaboration. -/
def forcingWeightA1122 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1122)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1122`. Computed during
elaboration. -/
def forcingWeightB1122 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1122)

/-- The stored weights of the row `1122` pass the kernel test. -/
theorem forcingWeight_check1122 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1122 forcingWeightA1122
      forcingWeightB1122 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1123`. Computed during
elaboration. -/
def forcingWeightA1123 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1123)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1123`. Computed during
elaboration. -/
def forcingWeightB1123 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1123)

/-- The stored weights of the row `1123` pass the kernel test. -/
theorem forcingWeight_check1123 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1123 forcingWeightA1123
      forcingWeightB1123 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1124`. Computed during
elaboration. -/
def forcingWeightA1124 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1124)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1124`. Computed during
elaboration. -/
def forcingWeightB1124 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1124)

/-- The stored weights of the row `1124` pass the kernel test. -/
theorem forcingWeight_check1124 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1124 forcingWeightA1124
      forcingWeightB1124 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1125`. Computed during
elaboration. -/
def forcingWeightA1125 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1125)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1125`. Computed during
elaboration. -/
def forcingWeightB1125 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1125)

/-- The stored weights of the row `1125` pass the kernel test. -/
theorem forcingWeight_check1125 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1125 forcingWeightA1125
      forcingWeightB1125 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1126`. Computed during
elaboration. -/
def forcingWeightA1126 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1126)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1126`. Computed during
elaboration. -/
def forcingWeightB1126 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1126)

/-- The stored weights of the row `1126` pass the kernel test. -/
theorem forcingWeight_check1126 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1126 forcingWeightA1126
      forcingWeightB1126 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1127`. Computed during
elaboration. -/
def forcingWeightA1127 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1127)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1127`. Computed during
elaboration. -/
def forcingWeightB1127 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1127)

/-- The stored weights of the row `1127` pass the kernel test. -/
theorem forcingWeight_check1127 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1127 forcingWeightA1127
      forcingWeightB1127 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1128`. Computed during
elaboration. -/
def forcingWeightA1128 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1128)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1128`. Computed during
elaboration. -/
def forcingWeightB1128 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1128)

/-- The stored weights of the row `1128` pass the kernel test. -/
theorem forcingWeight_check1128 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1128 forcingWeightA1128
      forcingWeightB1128 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1129`. Computed during
elaboration. -/
def forcingWeightA1129 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1129)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1129`. Computed during
elaboration. -/
def forcingWeightB1129 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1129)

/-- The stored weights of the row `1129` pass the kernel test. -/
theorem forcingWeight_check1129 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1129 forcingWeightA1129
      forcingWeightB1129 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1130`. Computed during
elaboration. -/
def forcingWeightA1130 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1130)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1130`. Computed during
elaboration. -/
def forcingWeightB1130 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1130)

/-- The stored weights of the row `1130` pass the kernel test. -/
theorem forcingWeight_check1130 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1130 forcingWeightA1130
      forcingWeightB1130 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1131`. Computed during
elaboration. -/
def forcingWeightA1131 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1131)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1131`. Computed during
elaboration. -/
def forcingWeightB1131 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1131)

/-- The stored weights of the row `1131` pass the kernel test. -/
theorem forcingWeight_check1131 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1131 forcingWeightA1131
      forcingWeightB1131 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1132`. Computed during
elaboration. -/
def forcingWeightA1132 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1132)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1132`. Computed during
elaboration. -/
def forcingWeightB1132 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1132)

/-- The stored weights of the row `1132` pass the kernel test. -/
theorem forcingWeight_check1132 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1132 forcingWeightA1132
      forcingWeightB1132 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1133`. Computed during
elaboration. -/
def forcingWeightA1133 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1133)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1133`. Computed during
elaboration. -/
def forcingWeightB1133 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1133)

/-- The stored weights of the row `1133` pass the kernel test. -/
theorem forcingWeight_check1133 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1133 forcingWeightA1133
      forcingWeightB1133 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1134`. Computed during
elaboration. -/
def forcingWeightA1134 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1134)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1134`. Computed during
elaboration. -/
def forcingWeightB1134 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1134)

/-- The stored weights of the row `1134` pass the kernel test. -/
theorem forcingWeight_check1134 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1134 forcingWeightA1134
      forcingWeightB1134 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1135`. Computed during
elaboration. -/
def forcingWeightA1135 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1135)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1135`. Computed during
elaboration. -/
def forcingWeightB1135 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1135)

/-- The stored weights of the row `1135` pass the kernel test. -/
theorem forcingWeight_check1135 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1135 forcingWeightA1135
      forcingWeightB1135 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1136`. Computed during
elaboration. -/
def forcingWeightA1136 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1136)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1136`. Computed during
elaboration. -/
def forcingWeightB1136 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1136)

/-- The stored weights of the row `1136` pass the kernel test. -/
theorem forcingWeight_check1136 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1136 forcingWeightA1136
      forcingWeightB1136 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1137`. Computed during
elaboration. -/
def forcingWeightA1137 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1137)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1137`. Computed during
elaboration. -/
def forcingWeightB1137 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1137)

/-- The stored weights of the row `1137` pass the kernel test. -/
theorem forcingWeight_check1137 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1137 forcingWeightA1137
      forcingWeightB1137 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1138`. Computed during
elaboration. -/
def forcingWeightA1138 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1138)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1138`. Computed during
elaboration. -/
def forcingWeightB1138 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1138)

/-- The stored weights of the row `1138` pass the kernel test. -/
theorem forcingWeight_check1138 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1138 forcingWeightA1138
      forcingWeightB1138 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1139`. Computed during
elaboration. -/
def forcingWeightA1139 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1139)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1139`. Computed during
elaboration. -/
def forcingWeightB1139 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1139)

/-- The stored weights of the row `1139` pass the kernel test. -/
theorem forcingWeight_check1139 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1139 forcingWeightA1139
      forcingWeightB1139 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1140`. Computed during
elaboration. -/
def forcingWeightA1140 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1140)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1140`. Computed during
elaboration. -/
def forcingWeightB1140 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1140)

/-- The stored weights of the row `1140` pass the kernel test. -/
theorem forcingWeight_check1140 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1140 forcingWeightA1140
      forcingWeightB1140 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1141`. Computed during
elaboration. -/
def forcingWeightA1141 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1141)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1141`. Computed during
elaboration. -/
def forcingWeightB1141 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1141)

/-- The stored weights of the row `1141` pass the kernel test. -/
theorem forcingWeight_check1141 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1141 forcingWeightA1141
      forcingWeightB1141 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1142`. Computed during
elaboration. -/
def forcingWeightA1142 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1142)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1142`. Computed during
elaboration. -/
def forcingWeightB1142 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1142)

/-- The stored weights of the row `1142` pass the kernel test. -/
theorem forcingWeight_check1142 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1142 forcingWeightA1142
      forcingWeightB1142 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1143`. Computed during
elaboration. -/
def forcingWeightA1143 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1143)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1143`. Computed during
elaboration. -/
def forcingWeightB1143 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1143)

/-- The stored weights of the row `1143` pass the kernel test. -/
theorem forcingWeight_check1143 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1143 forcingWeightA1143
      forcingWeightB1143 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1144`. Computed during
elaboration. -/
def forcingWeightA1144 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1144)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1144`. Computed during
elaboration. -/
def forcingWeightB1144 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1144)

/-- The stored weights of the row `1144` pass the kernel test. -/
theorem forcingWeight_check1144 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1144 forcingWeightA1144
      forcingWeightB1144 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1145`. Computed during
elaboration. -/
def forcingWeightA1145 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1145)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1145`. Computed during
elaboration. -/
def forcingWeightB1145 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1145)

/-- The stored weights of the row `1145` pass the kernel test. -/
theorem forcingWeight_check1145 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1145 forcingWeightA1145
      forcingWeightB1145 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1146`. Computed during
elaboration. -/
def forcingWeightA1146 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1146)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1146`. Computed during
elaboration. -/
def forcingWeightB1146 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1146)

/-- The stored weights of the row `1146` pass the kernel test. -/
theorem forcingWeight_check1146 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1146 forcingWeightA1146
      forcingWeightB1146 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1147`. Computed during
elaboration. -/
def forcingWeightA1147 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1147)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1147`. Computed during
elaboration. -/
def forcingWeightB1147 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1147)

/-- The stored weights of the row `1147` pass the kernel test. -/
theorem forcingWeight_check1147 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1147 forcingWeightA1147
      forcingWeightB1147 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1148`. Computed during
elaboration. -/
def forcingWeightA1148 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1148)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1148`. Computed during
elaboration. -/
def forcingWeightB1148 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1148)

/-- The stored weights of the row `1148` pass the kernel test. -/
theorem forcingWeight_check1148 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1148 forcingWeightA1148
      forcingWeightB1148 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1149`. Computed during
elaboration. -/
def forcingWeightA1149 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1149)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1149`. Computed during
elaboration. -/
def forcingWeightB1149 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1149)

/-- The stored weights of the row `1149` pass the kernel test. -/
theorem forcingWeight_check1149 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1149 forcingWeightA1149
      forcingWeightB1149 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1150`. Computed during
elaboration. -/
def forcingWeightA1150 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1150)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1150`. Computed during
elaboration. -/
def forcingWeightB1150 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1150)

/-- The stored weights of the row `1150` pass the kernel test. -/
theorem forcingWeight_check1150 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1150 forcingWeightA1150
      forcingWeightB1150 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1151`. Computed during
elaboration. -/
def forcingWeightA1151 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1151)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1151`. Computed during
elaboration. -/
def forcingWeightB1151 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1151)

/-- The stored weights of the row `1151` pass the kernel test. -/
theorem forcingWeight_check1151 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1151 forcingWeightA1151
      forcingWeightB1151 = true := by
  cega

/-- The stored numerators `a` of the rows `1120` to `1151`. -/
def forcingWeightAs35 : List ℕ := [
  forcingWeightA1120, forcingWeightA1121, forcingWeightA1122, forcingWeightA1123,
  forcingWeightA1124, forcingWeightA1125, forcingWeightA1126, forcingWeightA1127,
  forcingWeightA1128, forcingWeightA1129, forcingWeightA1130, forcingWeightA1131,
  forcingWeightA1132, forcingWeightA1133, forcingWeightA1134, forcingWeightA1135,
  forcingWeightA1136, forcingWeightA1137, forcingWeightA1138, forcingWeightA1139,
  forcingWeightA1140, forcingWeightA1141, forcingWeightA1142, forcingWeightA1143,
  forcingWeightA1144, forcingWeightA1145, forcingWeightA1146, forcingWeightA1147,
  forcingWeightA1148, forcingWeightA1149, forcingWeightA1150, forcingWeightA1151]

/-- The stored numerators `b` of the rows `1120` to `1151`. -/
def forcingWeightBs35 : List ℕ := [
  forcingWeightB1120, forcingWeightB1121, forcingWeightB1122, forcingWeightB1123,
  forcingWeightB1124, forcingWeightB1125, forcingWeightB1126, forcingWeightB1127,
  forcingWeightB1128, forcingWeightB1129, forcingWeightB1130, forcingWeightB1131,
  forcingWeightB1132, forcingWeightB1133, forcingWeightB1134, forcingWeightB1135,
  forcingWeightB1136, forcingWeightB1137, forcingWeightB1138, forcingWeightB1139,
  forcingWeightB1140, forcingWeightB1141, forcingWeightB1142, forcingWeightB1143,
  forcingWeightB1144, forcingWeightB1145, forcingWeightB1146, forcingWeightB1147,
  forcingWeightB1148, forcingWeightB1149, forcingWeightB1150, forcingWeightB1151]

/-- The rows `1120` to `1151` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check35 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1120 + r)
      (forcingWeightAs35.getD r 0) (forcingWeightBs35.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1120
  · exact forcingWeight_check1121
  · exact forcingWeight_check1122
  · exact forcingWeight_check1123
  · exact forcingWeight_check1124
  · exact forcingWeight_check1125
  · exact forcingWeight_check1126
  · exact forcingWeight_check1127
  · exact forcingWeight_check1128
  · exact forcingWeight_check1129
  · exact forcingWeight_check1130
  · exact forcingWeight_check1131
  · exact forcingWeight_check1132
  · exact forcingWeight_check1133
  · exact forcingWeight_check1134
  · exact forcingWeight_check1135
  · exact forcingWeight_check1136
  · exact forcingWeight_check1137
  · exact forcingWeight_check1138
  · exact forcingWeight_check1139
  · exact forcingWeight_check1140
  · exact forcingWeight_check1141
  · exact forcingWeight_check1142
  · exact forcingWeight_check1143
  · exact forcingWeight_check1144
  · exact forcingWeight_check1145
  · exact forcingWeight_check1146
  · exact forcingWeight_check1147
  · exact forcingWeight_check1148
  · exact forcingWeight_check1149
  · exact forcingWeight_check1150
  · exact forcingWeight_check1151

end NavierStokes.Nonuniqueness.Exact.November
