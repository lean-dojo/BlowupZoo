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
# The weights of the rows `1184` to `1210` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `1184` to `1210`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA1184` to `forcingWeightA1210`, `forcingWeightB1184` to
  `forcingWeightB1210`: the stored numerators.
* `forcingWeight_check1184` to `forcingWeight_check1210`: the rows pass the test.
* `forcingWeightAs37`, `forcingWeightBs37`, `forcingWeights_check37`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1184`. Computed during
elaboration. -/
def forcingWeightA1184 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1184)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1184`. Computed during
elaboration. -/
def forcingWeightB1184 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1184)

/-- The stored weights of the row `1184` pass the kernel test. -/
theorem forcingWeight_check1184 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1184 forcingWeightA1184
      forcingWeightB1184 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1185`. Computed during
elaboration. -/
def forcingWeightA1185 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1185)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1185`. Computed during
elaboration. -/
def forcingWeightB1185 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1185)

/-- The stored weights of the row `1185` pass the kernel test. -/
theorem forcingWeight_check1185 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1185 forcingWeightA1185
      forcingWeightB1185 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1186`. Computed during
elaboration. -/
def forcingWeightA1186 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1186)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1186`. Computed during
elaboration. -/
def forcingWeightB1186 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1186)

/-- The stored weights of the row `1186` pass the kernel test. -/
theorem forcingWeight_check1186 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1186 forcingWeightA1186
      forcingWeightB1186 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1187`. Computed during
elaboration. -/
def forcingWeightA1187 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1187)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1187`. Computed during
elaboration. -/
def forcingWeightB1187 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1187)

/-- The stored weights of the row `1187` pass the kernel test. -/
theorem forcingWeight_check1187 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1187 forcingWeightA1187
      forcingWeightB1187 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1188`. Computed during
elaboration. -/
def forcingWeightA1188 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1188)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1188`. Computed during
elaboration. -/
def forcingWeightB1188 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1188)

/-- The stored weights of the row `1188` pass the kernel test. -/
theorem forcingWeight_check1188 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1188 forcingWeightA1188
      forcingWeightB1188 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1189`. Computed during
elaboration. -/
def forcingWeightA1189 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1189)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1189`. Computed during
elaboration. -/
def forcingWeightB1189 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1189)

/-- The stored weights of the row `1189` pass the kernel test. -/
theorem forcingWeight_check1189 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1189 forcingWeightA1189
      forcingWeightB1189 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1190`. Computed during
elaboration. -/
def forcingWeightA1190 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1190)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1190`. Computed during
elaboration. -/
def forcingWeightB1190 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1190)

/-- The stored weights of the row `1190` pass the kernel test. -/
theorem forcingWeight_check1190 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1190 forcingWeightA1190
      forcingWeightB1190 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1191`. Computed during
elaboration. -/
def forcingWeightA1191 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1191)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1191`. Computed during
elaboration. -/
def forcingWeightB1191 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1191)

/-- The stored weights of the row `1191` pass the kernel test. -/
theorem forcingWeight_check1191 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1191 forcingWeightA1191
      forcingWeightB1191 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1192`. Computed during
elaboration. -/
def forcingWeightA1192 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1192)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1192`. Computed during
elaboration. -/
def forcingWeightB1192 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1192)

/-- The stored weights of the row `1192` pass the kernel test. -/
theorem forcingWeight_check1192 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1192 forcingWeightA1192
      forcingWeightB1192 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1193`. Computed during
elaboration. -/
def forcingWeightA1193 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1193)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1193`. Computed during
elaboration. -/
def forcingWeightB1193 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1193)

/-- The stored weights of the row `1193` pass the kernel test. -/
theorem forcingWeight_check1193 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1193 forcingWeightA1193
      forcingWeightB1193 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1194`. Computed during
elaboration. -/
def forcingWeightA1194 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1194)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1194`. Computed during
elaboration. -/
def forcingWeightB1194 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1194)

/-- The stored weights of the row `1194` pass the kernel test. -/
theorem forcingWeight_check1194 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1194 forcingWeightA1194
      forcingWeightB1194 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1195`. Computed during
elaboration. -/
def forcingWeightA1195 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1195)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1195`. Computed during
elaboration. -/
def forcingWeightB1195 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1195)

/-- The stored weights of the row `1195` pass the kernel test. -/
theorem forcingWeight_check1195 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1195 forcingWeightA1195
      forcingWeightB1195 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1196`. Computed during
elaboration. -/
def forcingWeightA1196 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1196)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1196`. Computed during
elaboration. -/
def forcingWeightB1196 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1196)

/-- The stored weights of the row `1196` pass the kernel test. -/
theorem forcingWeight_check1196 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1196 forcingWeightA1196
      forcingWeightB1196 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1197`. Computed during
elaboration. -/
def forcingWeightA1197 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1197)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1197`. Computed during
elaboration. -/
def forcingWeightB1197 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1197)

/-- The stored weights of the row `1197` pass the kernel test. -/
theorem forcingWeight_check1197 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1197 forcingWeightA1197
      forcingWeightB1197 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1198`. Computed during
elaboration. -/
def forcingWeightA1198 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1198)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1198`. Computed during
elaboration. -/
def forcingWeightB1198 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1198)

/-- The stored weights of the row `1198` pass the kernel test. -/
theorem forcingWeight_check1198 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1198 forcingWeightA1198
      forcingWeightB1198 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1199`. Computed during
elaboration. -/
def forcingWeightA1199 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1199)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1199`. Computed during
elaboration. -/
def forcingWeightB1199 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1199)

/-- The stored weights of the row `1199` pass the kernel test. -/
theorem forcingWeight_check1199 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1199 forcingWeightA1199
      forcingWeightB1199 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1200`. Computed during
elaboration. -/
def forcingWeightA1200 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1200)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1200`. Computed during
elaboration. -/
def forcingWeightB1200 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1200)

/-- The stored weights of the row `1200` pass the kernel test. -/
theorem forcingWeight_check1200 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1200 forcingWeightA1200
      forcingWeightB1200 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1201`. Computed during
elaboration. -/
def forcingWeightA1201 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1201)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1201`. Computed during
elaboration. -/
def forcingWeightB1201 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1201)

/-- The stored weights of the row `1201` pass the kernel test. -/
theorem forcingWeight_check1201 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1201 forcingWeightA1201
      forcingWeightB1201 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1202`. Computed during
elaboration. -/
def forcingWeightA1202 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1202)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1202`. Computed during
elaboration. -/
def forcingWeightB1202 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1202)

/-- The stored weights of the row `1202` pass the kernel test. -/
theorem forcingWeight_check1202 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1202 forcingWeightA1202
      forcingWeightB1202 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1203`. Computed during
elaboration. -/
def forcingWeightA1203 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1203)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1203`. Computed during
elaboration. -/
def forcingWeightB1203 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1203)

/-- The stored weights of the row `1203` pass the kernel test. -/
theorem forcingWeight_check1203 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1203 forcingWeightA1203
      forcingWeightB1203 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1204`. Computed during
elaboration. -/
def forcingWeightA1204 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1204)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1204`. Computed during
elaboration. -/
def forcingWeightB1204 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1204)

/-- The stored weights of the row `1204` pass the kernel test. -/
theorem forcingWeight_check1204 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1204 forcingWeightA1204
      forcingWeightB1204 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1205`. Computed during
elaboration. -/
def forcingWeightA1205 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1205)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1205`. Computed during
elaboration. -/
def forcingWeightB1205 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1205)

/-- The stored weights of the row `1205` pass the kernel test. -/
theorem forcingWeight_check1205 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1205 forcingWeightA1205
      forcingWeightB1205 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1206`. Computed during
elaboration. -/
def forcingWeightA1206 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1206)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1206`. Computed during
elaboration. -/
def forcingWeightB1206 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1206)

/-- The stored weights of the row `1206` pass the kernel test. -/
theorem forcingWeight_check1206 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1206 forcingWeightA1206
      forcingWeightB1206 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1207`. Computed during
elaboration. -/
def forcingWeightA1207 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1207)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1207`. Computed during
elaboration. -/
def forcingWeightB1207 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1207)

/-- The stored weights of the row `1207` pass the kernel test. -/
theorem forcingWeight_check1207 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1207 forcingWeightA1207
      forcingWeightB1207 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1208`. Computed during
elaboration. -/
def forcingWeightA1208 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1208)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1208`. Computed during
elaboration. -/
def forcingWeightB1208 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1208)

/-- The stored weights of the row `1208` pass the kernel test. -/
theorem forcingWeight_check1208 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1208 forcingWeightA1208
      forcingWeightB1208 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1209`. Computed during
elaboration. -/
def forcingWeightA1209 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1209)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1209`. Computed during
elaboration. -/
def forcingWeightB1209 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1209)

/-- The stored weights of the row `1209` pass the kernel test. -/
theorem forcingWeight_check1209 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1209 forcingWeightA1209
      forcingWeightB1209 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1210`. Computed during
elaboration. -/
def forcingWeightA1210 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1210)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1210`. Computed during
elaboration. -/
def forcingWeightB1210 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1210)

/-- The stored weights of the row `1210` pass the kernel test. -/
theorem forcingWeight_check1210 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1210 forcingWeightA1210
      forcingWeightB1210 = true := by
  cega

/-- The stored numerators `a` of the rows `1184` to `1210`. -/
def forcingWeightAs37 : List ℕ := [
  forcingWeightA1184, forcingWeightA1185, forcingWeightA1186, forcingWeightA1187,
  forcingWeightA1188, forcingWeightA1189, forcingWeightA1190, forcingWeightA1191,
  forcingWeightA1192, forcingWeightA1193, forcingWeightA1194, forcingWeightA1195,
  forcingWeightA1196, forcingWeightA1197, forcingWeightA1198, forcingWeightA1199,
  forcingWeightA1200, forcingWeightA1201, forcingWeightA1202, forcingWeightA1203,
  forcingWeightA1204, forcingWeightA1205, forcingWeightA1206, forcingWeightA1207,
  forcingWeightA1208, forcingWeightA1209, forcingWeightA1210]

/-- The stored numerators `b` of the rows `1184` to `1210`. -/
def forcingWeightBs37 : List ℕ := [
  forcingWeightB1184, forcingWeightB1185, forcingWeightB1186, forcingWeightB1187,
  forcingWeightB1188, forcingWeightB1189, forcingWeightB1190, forcingWeightB1191,
  forcingWeightB1192, forcingWeightB1193, forcingWeightB1194, forcingWeightB1195,
  forcingWeightB1196, forcingWeightB1197, forcingWeightB1198, forcingWeightB1199,
  forcingWeightB1200, forcingWeightB1201, forcingWeightB1202, forcingWeightB1203,
  forcingWeightB1204, forcingWeightB1205, forcingWeightB1206, forcingWeightB1207,
  forcingWeightB1208, forcingWeightB1209, forcingWeightB1210]

/-- The rows `1184` to `1210` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check37 : ∀ r < 27,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (1184 + r)
      (forcingWeightAs37.getD r 0) (forcingWeightBs37.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check1184
  · exact forcingWeight_check1185
  · exact forcingWeight_check1186
  · exact forcingWeight_check1187
  · exact forcingWeight_check1188
  · exact forcingWeight_check1189
  · exact forcingWeight_check1190
  · exact forcingWeight_check1191
  · exact forcingWeight_check1192
  · exact forcingWeight_check1193
  · exact forcingWeight_check1194
  · exact forcingWeight_check1195
  · exact forcingWeight_check1196
  · exact forcingWeight_check1197
  · exact forcingWeight_check1198
  · exact forcingWeight_check1199
  · exact forcingWeight_check1200
  · exact forcingWeight_check1201
  · exact forcingWeight_check1202
  · exact forcingWeight_check1203
  · exact forcingWeight_check1204
  · exact forcingWeight_check1205
  · exact forcingWeight_check1206
  · exact forcingWeight_check1207
  · exact forcingWeight_check1208
  · exact forcingWeight_check1209
  · exact forcingWeight_check1210

end NavierStokes.Nonuniqueness.Exact.November
