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
# The weights of the rows `192` to `223` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `192` to `223`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0192` to `forcingWeightA0223`, `forcingWeightB0192` to
  `forcingWeightB0223`: the stored numerators.
* `forcingWeight_check0192` to `forcingWeight_check0223`: the rows pass the test.
* `forcingWeightAs06`, `forcingWeightBs06`, `forcingWeights_check06`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `192`. Computed during
elaboration. -/
def forcingWeightA0192 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 192)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `192`. Computed during
elaboration. -/
def forcingWeightB0192 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 192)

/-- The stored weights of the row `192` pass the kernel test. -/
theorem forcingWeight_check0192 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 192 forcingWeightA0192
      forcingWeightB0192 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `193`. Computed during
elaboration. -/
def forcingWeightA0193 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 193)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `193`. Computed during
elaboration. -/
def forcingWeightB0193 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 193)

/-- The stored weights of the row `193` pass the kernel test. -/
theorem forcingWeight_check0193 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 193 forcingWeightA0193
      forcingWeightB0193 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `194`. Computed during
elaboration. -/
def forcingWeightA0194 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 194)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `194`. Computed during
elaboration. -/
def forcingWeightB0194 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 194)

/-- The stored weights of the row `194` pass the kernel test. -/
theorem forcingWeight_check0194 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 194 forcingWeightA0194
      forcingWeightB0194 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `195`. Computed during
elaboration. -/
def forcingWeightA0195 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 195)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `195`. Computed during
elaboration. -/
def forcingWeightB0195 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 195)

/-- The stored weights of the row `195` pass the kernel test. -/
theorem forcingWeight_check0195 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 195 forcingWeightA0195
      forcingWeightB0195 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `196`. Computed during
elaboration. -/
def forcingWeightA0196 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 196)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `196`. Computed during
elaboration. -/
def forcingWeightB0196 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 196)

/-- The stored weights of the row `196` pass the kernel test. -/
theorem forcingWeight_check0196 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 196 forcingWeightA0196
      forcingWeightB0196 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `197`. Computed during
elaboration. -/
def forcingWeightA0197 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 197)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `197`. Computed during
elaboration. -/
def forcingWeightB0197 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 197)

/-- The stored weights of the row `197` pass the kernel test. -/
theorem forcingWeight_check0197 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 197 forcingWeightA0197
      forcingWeightB0197 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `198`. Computed during
elaboration. -/
def forcingWeightA0198 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 198)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `198`. Computed during
elaboration. -/
def forcingWeightB0198 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 198)

/-- The stored weights of the row `198` pass the kernel test. -/
theorem forcingWeight_check0198 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 198 forcingWeightA0198
      forcingWeightB0198 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `199`. Computed during
elaboration. -/
def forcingWeightA0199 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 199)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `199`. Computed during
elaboration. -/
def forcingWeightB0199 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 199)

/-- The stored weights of the row `199` pass the kernel test. -/
theorem forcingWeight_check0199 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 199 forcingWeightA0199
      forcingWeightB0199 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `200`. Computed during
elaboration. -/
def forcingWeightA0200 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 200)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `200`. Computed during
elaboration. -/
def forcingWeightB0200 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 200)

/-- The stored weights of the row `200` pass the kernel test. -/
theorem forcingWeight_check0200 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 200 forcingWeightA0200
      forcingWeightB0200 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `201`. Computed during
elaboration. -/
def forcingWeightA0201 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 201)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `201`. Computed during
elaboration. -/
def forcingWeightB0201 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 201)

/-- The stored weights of the row `201` pass the kernel test. -/
theorem forcingWeight_check0201 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 201 forcingWeightA0201
      forcingWeightB0201 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `202`. Computed during
elaboration. -/
def forcingWeightA0202 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 202)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `202`. Computed during
elaboration. -/
def forcingWeightB0202 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 202)

/-- The stored weights of the row `202` pass the kernel test. -/
theorem forcingWeight_check0202 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 202 forcingWeightA0202
      forcingWeightB0202 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `203`. Computed during
elaboration. -/
def forcingWeightA0203 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 203)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `203`. Computed during
elaboration. -/
def forcingWeightB0203 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 203)

/-- The stored weights of the row `203` pass the kernel test. -/
theorem forcingWeight_check0203 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 203 forcingWeightA0203
      forcingWeightB0203 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `204`. Computed during
elaboration. -/
def forcingWeightA0204 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 204)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `204`. Computed during
elaboration. -/
def forcingWeightB0204 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 204)

/-- The stored weights of the row `204` pass the kernel test. -/
theorem forcingWeight_check0204 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 204 forcingWeightA0204
      forcingWeightB0204 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `205`. Computed during
elaboration. -/
def forcingWeightA0205 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 205)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `205`. Computed during
elaboration. -/
def forcingWeightB0205 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 205)

/-- The stored weights of the row `205` pass the kernel test. -/
theorem forcingWeight_check0205 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 205 forcingWeightA0205
      forcingWeightB0205 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `206`. Computed during
elaboration. -/
def forcingWeightA0206 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 206)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `206`. Computed during
elaboration. -/
def forcingWeightB0206 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 206)

/-- The stored weights of the row `206` pass the kernel test. -/
theorem forcingWeight_check0206 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 206 forcingWeightA0206
      forcingWeightB0206 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `207`. Computed during
elaboration. -/
def forcingWeightA0207 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 207)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `207`. Computed during
elaboration. -/
def forcingWeightB0207 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 207)

/-- The stored weights of the row `207` pass the kernel test. -/
theorem forcingWeight_check0207 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 207 forcingWeightA0207
      forcingWeightB0207 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `208`. Computed during
elaboration. -/
def forcingWeightA0208 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 208)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `208`. Computed during
elaboration. -/
def forcingWeightB0208 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 208)

/-- The stored weights of the row `208` pass the kernel test. -/
theorem forcingWeight_check0208 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 208 forcingWeightA0208
      forcingWeightB0208 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `209`. Computed during
elaboration. -/
def forcingWeightA0209 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 209)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `209`. Computed during
elaboration. -/
def forcingWeightB0209 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 209)

/-- The stored weights of the row `209` pass the kernel test. -/
theorem forcingWeight_check0209 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 209 forcingWeightA0209
      forcingWeightB0209 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `210`. Computed during
elaboration. -/
def forcingWeightA0210 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 210)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `210`. Computed during
elaboration. -/
def forcingWeightB0210 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 210)

/-- The stored weights of the row `210` pass the kernel test. -/
theorem forcingWeight_check0210 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 210 forcingWeightA0210
      forcingWeightB0210 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `211`. Computed during
elaboration. -/
def forcingWeightA0211 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 211)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `211`. Computed during
elaboration. -/
def forcingWeightB0211 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 211)

/-- The stored weights of the row `211` pass the kernel test. -/
theorem forcingWeight_check0211 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 211 forcingWeightA0211
      forcingWeightB0211 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `212`. Computed during
elaboration. -/
def forcingWeightA0212 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 212)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `212`. Computed during
elaboration. -/
def forcingWeightB0212 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 212)

/-- The stored weights of the row `212` pass the kernel test. -/
theorem forcingWeight_check0212 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 212 forcingWeightA0212
      forcingWeightB0212 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `213`. Computed during
elaboration. -/
def forcingWeightA0213 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 213)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `213`. Computed during
elaboration. -/
def forcingWeightB0213 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 213)

/-- The stored weights of the row `213` pass the kernel test. -/
theorem forcingWeight_check0213 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 213 forcingWeightA0213
      forcingWeightB0213 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `214`. Computed during
elaboration. -/
def forcingWeightA0214 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 214)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `214`. Computed during
elaboration. -/
def forcingWeightB0214 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 214)

/-- The stored weights of the row `214` pass the kernel test. -/
theorem forcingWeight_check0214 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 214 forcingWeightA0214
      forcingWeightB0214 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `215`. Computed during
elaboration. -/
def forcingWeightA0215 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 215)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `215`. Computed during
elaboration. -/
def forcingWeightB0215 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 215)

/-- The stored weights of the row `215` pass the kernel test. -/
theorem forcingWeight_check0215 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 215 forcingWeightA0215
      forcingWeightB0215 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `216`. Computed during
elaboration. -/
def forcingWeightA0216 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 216)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `216`. Computed during
elaboration. -/
def forcingWeightB0216 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 216)

/-- The stored weights of the row `216` pass the kernel test. -/
theorem forcingWeight_check0216 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 216 forcingWeightA0216
      forcingWeightB0216 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `217`. Computed during
elaboration. -/
def forcingWeightA0217 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 217)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `217`. Computed during
elaboration. -/
def forcingWeightB0217 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 217)

/-- The stored weights of the row `217` pass the kernel test. -/
theorem forcingWeight_check0217 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 217 forcingWeightA0217
      forcingWeightB0217 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `218`. Computed during
elaboration. -/
def forcingWeightA0218 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 218)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `218`. Computed during
elaboration. -/
def forcingWeightB0218 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 218)

/-- The stored weights of the row `218` pass the kernel test. -/
theorem forcingWeight_check0218 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 218 forcingWeightA0218
      forcingWeightB0218 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `219`. Computed during
elaboration. -/
def forcingWeightA0219 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 219)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `219`. Computed during
elaboration. -/
def forcingWeightB0219 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 219)

/-- The stored weights of the row `219` pass the kernel test. -/
theorem forcingWeight_check0219 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 219 forcingWeightA0219
      forcingWeightB0219 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `220`. Computed during
elaboration. -/
def forcingWeightA0220 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 220)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `220`. Computed during
elaboration. -/
def forcingWeightB0220 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 220)

/-- The stored weights of the row `220` pass the kernel test. -/
theorem forcingWeight_check0220 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 220 forcingWeightA0220
      forcingWeightB0220 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `221`. Computed during
elaboration. -/
def forcingWeightA0221 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 221)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `221`. Computed during
elaboration. -/
def forcingWeightB0221 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 221)

/-- The stored weights of the row `221` pass the kernel test. -/
theorem forcingWeight_check0221 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 221 forcingWeightA0221
      forcingWeightB0221 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `222`. Computed during
elaboration. -/
def forcingWeightA0222 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 222)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `222`. Computed during
elaboration. -/
def forcingWeightB0222 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 222)

/-- The stored weights of the row `222` pass the kernel test. -/
theorem forcingWeight_check0222 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 222 forcingWeightA0222
      forcingWeightB0222 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `223`. Computed during
elaboration. -/
def forcingWeightA0223 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 223)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `223`. Computed during
elaboration. -/
def forcingWeightB0223 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 223)

/-- The stored weights of the row `223` pass the kernel test. -/
theorem forcingWeight_check0223 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 223 forcingWeightA0223
      forcingWeightB0223 = true := by
  cega

/-- The stored numerators `a` of the rows `192` to `223`. -/
def forcingWeightAs06 : List ℕ := [
  forcingWeightA0192, forcingWeightA0193, forcingWeightA0194, forcingWeightA0195,
  forcingWeightA0196, forcingWeightA0197, forcingWeightA0198, forcingWeightA0199,
  forcingWeightA0200, forcingWeightA0201, forcingWeightA0202, forcingWeightA0203,
  forcingWeightA0204, forcingWeightA0205, forcingWeightA0206, forcingWeightA0207,
  forcingWeightA0208, forcingWeightA0209, forcingWeightA0210, forcingWeightA0211,
  forcingWeightA0212, forcingWeightA0213, forcingWeightA0214, forcingWeightA0215,
  forcingWeightA0216, forcingWeightA0217, forcingWeightA0218, forcingWeightA0219,
  forcingWeightA0220, forcingWeightA0221, forcingWeightA0222, forcingWeightA0223]

/-- The stored numerators `b` of the rows `192` to `223`. -/
def forcingWeightBs06 : List ℕ := [
  forcingWeightB0192, forcingWeightB0193, forcingWeightB0194, forcingWeightB0195,
  forcingWeightB0196, forcingWeightB0197, forcingWeightB0198, forcingWeightB0199,
  forcingWeightB0200, forcingWeightB0201, forcingWeightB0202, forcingWeightB0203,
  forcingWeightB0204, forcingWeightB0205, forcingWeightB0206, forcingWeightB0207,
  forcingWeightB0208, forcingWeightB0209, forcingWeightB0210, forcingWeightB0211,
  forcingWeightB0212, forcingWeightB0213, forcingWeightB0214, forcingWeightB0215,
  forcingWeightB0216, forcingWeightB0217, forcingWeightB0218, forcingWeightB0219,
  forcingWeightB0220, forcingWeightB0221, forcingWeightB0222, forcingWeightB0223]

/-- The rows `192` to `223` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check06 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (192 + r)
      (forcingWeightAs06.getD r 0) (forcingWeightBs06.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0192
  · exact forcingWeight_check0193
  · exact forcingWeight_check0194
  · exact forcingWeight_check0195
  · exact forcingWeight_check0196
  · exact forcingWeight_check0197
  · exact forcingWeight_check0198
  · exact forcingWeight_check0199
  · exact forcingWeight_check0200
  · exact forcingWeight_check0201
  · exact forcingWeight_check0202
  · exact forcingWeight_check0203
  · exact forcingWeight_check0204
  · exact forcingWeight_check0205
  · exact forcingWeight_check0206
  · exact forcingWeight_check0207
  · exact forcingWeight_check0208
  · exact forcingWeight_check0209
  · exact forcingWeight_check0210
  · exact forcingWeight_check0211
  · exact forcingWeight_check0212
  · exact forcingWeight_check0213
  · exact forcingWeight_check0214
  · exact forcingWeight_check0215
  · exact forcingWeight_check0216
  · exact forcingWeight_check0217
  · exact forcingWeight_check0218
  · exact forcingWeight_check0219
  · exact forcingWeight_check0220
  · exact forcingWeight_check0221
  · exact forcingWeight_check0222
  · exact forcingWeight_check0223

end NavierStokes.Nonuniqueness.Exact.November
