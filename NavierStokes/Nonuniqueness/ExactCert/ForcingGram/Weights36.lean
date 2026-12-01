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
# The weights of the rows `1152` to `1183` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1152` to `1183`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1152` to `forcingWeightA1183`, `forcingWeightB1152` to
  `forcingWeightB1183`: the stored numerators.
* `forcingWeight_check1152` to `forcingWeight_check1183`: the rows pass the test.
* `forcingWeightAs36`, `forcingWeightBs36`, `forcingWeights_check36`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1152`. Computed during
elaboration. -/
def forcingWeightA1152 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1152)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1152`. Computed during
elaboration. -/
def forcingWeightB1152 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1152)

/-- The stored weights of the row `1152` pass the kernel test. -/
theorem forcingWeight_check1152 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1152 forcingWeightA1152
      forcingWeightB1152 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1153`. Computed during
elaboration. -/
def forcingWeightA1153 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1153)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1153`. Computed during
elaboration. -/
def forcingWeightB1153 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1153)

/-- The stored weights of the row `1153` pass the kernel test. -/
theorem forcingWeight_check1153 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1153 forcingWeightA1153
      forcingWeightB1153 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1154`. Computed during
elaboration. -/
def forcingWeightA1154 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1154)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1154`. Computed during
elaboration. -/
def forcingWeightB1154 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1154)

/-- The stored weights of the row `1154` pass the kernel test. -/
theorem forcingWeight_check1154 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1154 forcingWeightA1154
      forcingWeightB1154 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1155`. Computed during
elaboration. -/
def forcingWeightA1155 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1155)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1155`. Computed during
elaboration. -/
def forcingWeightB1155 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1155)

/-- The stored weights of the row `1155` pass the kernel test. -/
theorem forcingWeight_check1155 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1155 forcingWeightA1155
      forcingWeightB1155 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1156`. Computed during
elaboration. -/
def forcingWeightA1156 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1156)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1156`. Computed during
elaboration. -/
def forcingWeightB1156 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1156)

/-- The stored weights of the row `1156` pass the kernel test. -/
theorem forcingWeight_check1156 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1156 forcingWeightA1156
      forcingWeightB1156 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1157`. Computed during
elaboration. -/
def forcingWeightA1157 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1157)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1157`. Computed during
elaboration. -/
def forcingWeightB1157 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1157)

/-- The stored weights of the row `1157` pass the kernel test. -/
theorem forcingWeight_check1157 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1157 forcingWeightA1157
      forcingWeightB1157 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1158`. Computed during
elaboration. -/
def forcingWeightA1158 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1158)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1158`. Computed during
elaboration. -/
def forcingWeightB1158 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1158)

/-- The stored weights of the row `1158` pass the kernel test. -/
theorem forcingWeight_check1158 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1158 forcingWeightA1158
      forcingWeightB1158 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1159`. Computed during
elaboration. -/
def forcingWeightA1159 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1159)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1159`. Computed during
elaboration. -/
def forcingWeightB1159 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1159)

/-- The stored weights of the row `1159` pass the kernel test. -/
theorem forcingWeight_check1159 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1159 forcingWeightA1159
      forcingWeightB1159 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1160`. Computed during
elaboration. -/
def forcingWeightA1160 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1160)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1160`. Computed during
elaboration. -/
def forcingWeightB1160 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1160)

/-- The stored weights of the row `1160` pass the kernel test. -/
theorem forcingWeight_check1160 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1160 forcingWeightA1160
      forcingWeightB1160 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1161`. Computed during
elaboration. -/
def forcingWeightA1161 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1161)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1161`. Computed during
elaboration. -/
def forcingWeightB1161 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1161)

/-- The stored weights of the row `1161` pass the kernel test. -/
theorem forcingWeight_check1161 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1161 forcingWeightA1161
      forcingWeightB1161 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1162`. Computed during
elaboration. -/
def forcingWeightA1162 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1162)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1162`. Computed during
elaboration. -/
def forcingWeightB1162 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1162)

/-- The stored weights of the row `1162` pass the kernel test. -/
theorem forcingWeight_check1162 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1162 forcingWeightA1162
      forcingWeightB1162 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1163`. Computed during
elaboration. -/
def forcingWeightA1163 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1163)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1163`. Computed during
elaboration. -/
def forcingWeightB1163 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1163)

/-- The stored weights of the row `1163` pass the kernel test. -/
theorem forcingWeight_check1163 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1163 forcingWeightA1163
      forcingWeightB1163 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1164`. Computed during
elaboration. -/
def forcingWeightA1164 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1164)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1164`. Computed during
elaboration. -/
def forcingWeightB1164 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1164)

/-- The stored weights of the row `1164` pass the kernel test. -/
theorem forcingWeight_check1164 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1164 forcingWeightA1164
      forcingWeightB1164 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1165`. Computed during
elaboration. -/
def forcingWeightA1165 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1165)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1165`. Computed during
elaboration. -/
def forcingWeightB1165 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1165)

/-- The stored weights of the row `1165` pass the kernel test. -/
theorem forcingWeight_check1165 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1165 forcingWeightA1165
      forcingWeightB1165 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1166`. Computed during
elaboration. -/
def forcingWeightA1166 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1166)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1166`. Computed during
elaboration. -/
def forcingWeightB1166 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1166)

/-- The stored weights of the row `1166` pass the kernel test. -/
theorem forcingWeight_check1166 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1166 forcingWeightA1166
      forcingWeightB1166 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1167`. Computed during
elaboration. -/
def forcingWeightA1167 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1167)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1167`. Computed during
elaboration. -/
def forcingWeightB1167 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1167)

/-- The stored weights of the row `1167` pass the kernel test. -/
theorem forcingWeight_check1167 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1167 forcingWeightA1167
      forcingWeightB1167 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1168`. Computed during
elaboration. -/
def forcingWeightA1168 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1168)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1168`. Computed during
elaboration. -/
def forcingWeightB1168 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1168)

/-- The stored weights of the row `1168` pass the kernel test. -/
theorem forcingWeight_check1168 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1168 forcingWeightA1168
      forcingWeightB1168 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1169`. Computed during
elaboration. -/
def forcingWeightA1169 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1169)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1169`. Computed during
elaboration. -/
def forcingWeightB1169 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1169)

/-- The stored weights of the row `1169` pass the kernel test. -/
theorem forcingWeight_check1169 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1169 forcingWeightA1169
      forcingWeightB1169 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1170`. Computed during
elaboration. -/
def forcingWeightA1170 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1170)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1170`. Computed during
elaboration. -/
def forcingWeightB1170 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1170)

/-- The stored weights of the row `1170` pass the kernel test. -/
theorem forcingWeight_check1170 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1170 forcingWeightA1170
      forcingWeightB1170 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1171`. Computed during
elaboration. -/
def forcingWeightA1171 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1171)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1171`. Computed during
elaboration. -/
def forcingWeightB1171 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1171)

/-- The stored weights of the row `1171` pass the kernel test. -/
theorem forcingWeight_check1171 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1171 forcingWeightA1171
      forcingWeightB1171 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1172`. Computed during
elaboration. -/
def forcingWeightA1172 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1172)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1172`. Computed during
elaboration. -/
def forcingWeightB1172 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1172)

/-- The stored weights of the row `1172` pass the kernel test. -/
theorem forcingWeight_check1172 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1172 forcingWeightA1172
      forcingWeightB1172 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1173`. Computed during
elaboration. -/
def forcingWeightA1173 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1173)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1173`. Computed during
elaboration. -/
def forcingWeightB1173 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1173)

/-- The stored weights of the row `1173` pass the kernel test. -/
theorem forcingWeight_check1173 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1173 forcingWeightA1173
      forcingWeightB1173 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1174`. Computed during
elaboration. -/
def forcingWeightA1174 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1174)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1174`. Computed during
elaboration. -/
def forcingWeightB1174 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1174)

/-- The stored weights of the row `1174` pass the kernel test. -/
theorem forcingWeight_check1174 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1174 forcingWeightA1174
      forcingWeightB1174 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1175`. Computed during
elaboration. -/
def forcingWeightA1175 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1175)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1175`. Computed during
elaboration. -/
def forcingWeightB1175 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1175)

/-- The stored weights of the row `1175` pass the kernel test. -/
theorem forcingWeight_check1175 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1175 forcingWeightA1175
      forcingWeightB1175 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1176`. Computed during
elaboration. -/
def forcingWeightA1176 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1176)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1176`. Computed during
elaboration. -/
def forcingWeightB1176 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1176)

/-- The stored weights of the row `1176` pass the kernel test. -/
theorem forcingWeight_check1176 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1176 forcingWeightA1176
      forcingWeightB1176 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1177`. Computed during
elaboration. -/
def forcingWeightA1177 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1177)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1177`. Computed during
elaboration. -/
def forcingWeightB1177 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1177)

/-- The stored weights of the row `1177` pass the kernel test. -/
theorem forcingWeight_check1177 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1177 forcingWeightA1177
      forcingWeightB1177 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1178`. Computed during
elaboration. -/
def forcingWeightA1178 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1178)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1178`. Computed during
elaboration. -/
def forcingWeightB1178 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1178)

/-- The stored weights of the row `1178` pass the kernel test. -/
theorem forcingWeight_check1178 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1178 forcingWeightA1178
      forcingWeightB1178 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1179`. Computed during
elaboration. -/
def forcingWeightA1179 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1179)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1179`. Computed during
elaboration. -/
def forcingWeightB1179 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1179)

/-- The stored weights of the row `1179` pass the kernel test. -/
theorem forcingWeight_check1179 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1179 forcingWeightA1179
      forcingWeightB1179 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1180`. Computed during
elaboration. -/
def forcingWeightA1180 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1180)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1180`. Computed during
elaboration. -/
def forcingWeightB1180 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1180)

/-- The stored weights of the row `1180` pass the kernel test. -/
theorem forcingWeight_check1180 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1180 forcingWeightA1180
      forcingWeightB1180 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1181`. Computed during
elaboration. -/
def forcingWeightA1181 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1181)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1181`. Computed during
elaboration. -/
def forcingWeightB1181 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1181)

/-- The stored weights of the row `1181` pass the kernel test. -/
theorem forcingWeight_check1181 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1181 forcingWeightA1181
      forcingWeightB1181 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1182`. Computed during
elaboration. -/
def forcingWeightA1182 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1182)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1182`. Computed during
elaboration. -/
def forcingWeightB1182 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1182)

/-- The stored weights of the row `1182` pass the kernel test. -/
theorem forcingWeight_check1182 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1182 forcingWeightA1182
      forcingWeightB1182 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1183`. Computed during
elaboration. -/
def forcingWeightA1183 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1183)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1183`. Computed during
elaboration. -/
def forcingWeightB1183 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1183)

/-- The stored weights of the row `1183` pass the kernel test. -/
theorem forcingWeight_check1183 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1183 forcingWeightA1183
      forcingWeightB1183 = true := by
  cega

/-- The stored numerators `a` of the rows `1152` to `1183`. -/
def forcingWeightAs36 : List ℕ := [
  forcingWeightA1152, forcingWeightA1153, forcingWeightA1154, forcingWeightA1155,
  forcingWeightA1156, forcingWeightA1157, forcingWeightA1158, forcingWeightA1159,
  forcingWeightA1160, forcingWeightA1161, forcingWeightA1162, forcingWeightA1163,
  forcingWeightA1164, forcingWeightA1165, forcingWeightA1166, forcingWeightA1167,
  forcingWeightA1168, forcingWeightA1169, forcingWeightA1170, forcingWeightA1171,
  forcingWeightA1172, forcingWeightA1173, forcingWeightA1174, forcingWeightA1175,
  forcingWeightA1176, forcingWeightA1177, forcingWeightA1178, forcingWeightA1179,
  forcingWeightA1180, forcingWeightA1181, forcingWeightA1182, forcingWeightA1183]

/-- The stored numerators `b` of the rows `1152` to `1183`. -/
def forcingWeightBs36 : List ℕ := [
  forcingWeightB1152, forcingWeightB1153, forcingWeightB1154, forcingWeightB1155,
  forcingWeightB1156, forcingWeightB1157, forcingWeightB1158, forcingWeightB1159,
  forcingWeightB1160, forcingWeightB1161, forcingWeightB1162, forcingWeightB1163,
  forcingWeightB1164, forcingWeightB1165, forcingWeightB1166, forcingWeightB1167,
  forcingWeightB1168, forcingWeightB1169, forcingWeightB1170, forcingWeightB1171,
  forcingWeightB1172, forcingWeightB1173, forcingWeightB1174, forcingWeightB1175,
  forcingWeightB1176, forcingWeightB1177, forcingWeightB1178, forcingWeightB1179,
  forcingWeightB1180, forcingWeightB1181, forcingWeightB1182, forcingWeightB1183]

/-- The rows `1152` to `1183` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check36 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1152 + r)
      (forcingWeightAs36.getD r 0) (forcingWeightBs36.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1152
  · exact forcingWeight_check1153
  · exact forcingWeight_check1154
  · exact forcingWeight_check1155
  · exact forcingWeight_check1156
  · exact forcingWeight_check1157
  · exact forcingWeight_check1158
  · exact forcingWeight_check1159
  · exact forcingWeight_check1160
  · exact forcingWeight_check1161
  · exact forcingWeight_check1162
  · exact forcingWeight_check1163
  · exact forcingWeight_check1164
  · exact forcingWeight_check1165
  · exact forcingWeight_check1166
  · exact forcingWeight_check1167
  · exact forcingWeight_check1168
  · exact forcingWeight_check1169
  · exact forcingWeight_check1170
  · exact forcingWeight_check1171
  · exact forcingWeight_check1172
  · exact forcingWeight_check1173
  · exact forcingWeight_check1174
  · exact forcingWeight_check1175
  · exact forcingWeight_check1176
  · exact forcingWeight_check1177
  · exact forcingWeight_check1178
  · exact forcingWeight_check1179
  · exact forcingWeight_check1180
  · exact forcingWeight_check1181
  · exact forcingWeight_check1182
  · exact forcingWeight_check1183

end NavierStokes.Nonuniqueness.Exact.November
