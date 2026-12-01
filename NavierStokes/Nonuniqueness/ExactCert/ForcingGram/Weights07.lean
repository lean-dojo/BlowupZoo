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
# The weights of the rows `224` to `255` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `224` to `255`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0224` to `forcingWeightA0255`, `forcingWeightB0224` to
  `forcingWeightB0255`: the stored numerators.
* `forcingWeight_check0224` to `forcingWeight_check0255`: the rows pass the test.
* `forcingWeightAs07`, `forcingWeightBs07`, `forcingWeights_check07`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `224`. Computed during
elaboration. -/
def forcingWeightA0224 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 224)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `224`. Computed during
elaboration. -/
def forcingWeightB0224 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 224)

/-- The stored weights of the row `224` pass the kernel test. -/
theorem forcingWeight_check0224 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 224 forcingWeightA0224
      forcingWeightB0224 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `225`. Computed during
elaboration. -/
def forcingWeightA0225 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 225)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `225`. Computed during
elaboration. -/
def forcingWeightB0225 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 225)

/-- The stored weights of the row `225` pass the kernel test. -/
theorem forcingWeight_check0225 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 225 forcingWeightA0225
      forcingWeightB0225 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `226`. Computed during
elaboration. -/
def forcingWeightA0226 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 226)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `226`. Computed during
elaboration. -/
def forcingWeightB0226 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 226)

/-- The stored weights of the row `226` pass the kernel test. -/
theorem forcingWeight_check0226 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 226 forcingWeightA0226
      forcingWeightB0226 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `227`. Computed during
elaboration. -/
def forcingWeightA0227 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 227)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `227`. Computed during
elaboration. -/
def forcingWeightB0227 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 227)

/-- The stored weights of the row `227` pass the kernel test. -/
theorem forcingWeight_check0227 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 227 forcingWeightA0227
      forcingWeightB0227 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `228`. Computed during
elaboration. -/
def forcingWeightA0228 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 228)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `228`. Computed during
elaboration. -/
def forcingWeightB0228 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 228)

/-- The stored weights of the row `228` pass the kernel test. -/
theorem forcingWeight_check0228 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 228 forcingWeightA0228
      forcingWeightB0228 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `229`. Computed during
elaboration. -/
def forcingWeightA0229 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 229)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `229`. Computed during
elaboration. -/
def forcingWeightB0229 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 229)

/-- The stored weights of the row `229` pass the kernel test. -/
theorem forcingWeight_check0229 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 229 forcingWeightA0229
      forcingWeightB0229 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `230`. Computed during
elaboration. -/
def forcingWeightA0230 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 230)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `230`. Computed during
elaboration. -/
def forcingWeightB0230 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 230)

/-- The stored weights of the row `230` pass the kernel test. -/
theorem forcingWeight_check0230 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 230 forcingWeightA0230
      forcingWeightB0230 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `231`. Computed during
elaboration. -/
def forcingWeightA0231 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 231)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `231`. Computed during
elaboration. -/
def forcingWeightB0231 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 231)

/-- The stored weights of the row `231` pass the kernel test. -/
theorem forcingWeight_check0231 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 231 forcingWeightA0231
      forcingWeightB0231 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `232`. Computed during
elaboration. -/
def forcingWeightA0232 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 232)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `232`. Computed during
elaboration. -/
def forcingWeightB0232 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 232)

/-- The stored weights of the row `232` pass the kernel test. -/
theorem forcingWeight_check0232 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 232 forcingWeightA0232
      forcingWeightB0232 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `233`. Computed during
elaboration. -/
def forcingWeightA0233 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 233)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `233`. Computed during
elaboration. -/
def forcingWeightB0233 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 233)

/-- The stored weights of the row `233` pass the kernel test. -/
theorem forcingWeight_check0233 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 233 forcingWeightA0233
      forcingWeightB0233 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `234`. Computed during
elaboration. -/
def forcingWeightA0234 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 234)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `234`. Computed during
elaboration. -/
def forcingWeightB0234 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 234)

/-- The stored weights of the row `234` pass the kernel test. -/
theorem forcingWeight_check0234 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 234 forcingWeightA0234
      forcingWeightB0234 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `235`. Computed during
elaboration. -/
def forcingWeightA0235 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 235)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `235`. Computed during
elaboration. -/
def forcingWeightB0235 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 235)

/-- The stored weights of the row `235` pass the kernel test. -/
theorem forcingWeight_check0235 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 235 forcingWeightA0235
      forcingWeightB0235 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `236`. Computed during
elaboration. -/
def forcingWeightA0236 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 236)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `236`. Computed during
elaboration. -/
def forcingWeightB0236 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 236)

/-- The stored weights of the row `236` pass the kernel test. -/
theorem forcingWeight_check0236 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 236 forcingWeightA0236
      forcingWeightB0236 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `237`. Computed during
elaboration. -/
def forcingWeightA0237 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 237)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `237`. Computed during
elaboration. -/
def forcingWeightB0237 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 237)

/-- The stored weights of the row `237` pass the kernel test. -/
theorem forcingWeight_check0237 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 237 forcingWeightA0237
      forcingWeightB0237 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `238`. Computed during
elaboration. -/
def forcingWeightA0238 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 238)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `238`. Computed during
elaboration. -/
def forcingWeightB0238 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 238)

/-- The stored weights of the row `238` pass the kernel test. -/
theorem forcingWeight_check0238 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 238 forcingWeightA0238
      forcingWeightB0238 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `239`. Computed during
elaboration. -/
def forcingWeightA0239 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 239)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `239`. Computed during
elaboration. -/
def forcingWeightB0239 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 239)

/-- The stored weights of the row `239` pass the kernel test. -/
theorem forcingWeight_check0239 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 239 forcingWeightA0239
      forcingWeightB0239 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `240`. Computed during
elaboration. -/
def forcingWeightA0240 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 240)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `240`. Computed during
elaboration. -/
def forcingWeightB0240 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 240)

/-- The stored weights of the row `240` pass the kernel test. -/
theorem forcingWeight_check0240 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 240 forcingWeightA0240
      forcingWeightB0240 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `241`. Computed during
elaboration. -/
def forcingWeightA0241 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 241)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `241`. Computed during
elaboration. -/
def forcingWeightB0241 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 241)

/-- The stored weights of the row `241` pass the kernel test. -/
theorem forcingWeight_check0241 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 241 forcingWeightA0241
      forcingWeightB0241 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `242`. Computed during
elaboration. -/
def forcingWeightA0242 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 242)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `242`. Computed during
elaboration. -/
def forcingWeightB0242 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 242)

/-- The stored weights of the row `242` pass the kernel test. -/
theorem forcingWeight_check0242 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 242 forcingWeightA0242
      forcingWeightB0242 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `243`. Computed during
elaboration. -/
def forcingWeightA0243 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 243)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `243`. Computed during
elaboration. -/
def forcingWeightB0243 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 243)

/-- The stored weights of the row `243` pass the kernel test. -/
theorem forcingWeight_check0243 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 243 forcingWeightA0243
      forcingWeightB0243 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `244`. Computed during
elaboration. -/
def forcingWeightA0244 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 244)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `244`. Computed during
elaboration. -/
def forcingWeightB0244 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 244)

/-- The stored weights of the row `244` pass the kernel test. -/
theorem forcingWeight_check0244 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 244 forcingWeightA0244
      forcingWeightB0244 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `245`. Computed during
elaboration. -/
def forcingWeightA0245 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 245)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `245`. Computed during
elaboration. -/
def forcingWeightB0245 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 245)

/-- The stored weights of the row `245` pass the kernel test. -/
theorem forcingWeight_check0245 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 245 forcingWeightA0245
      forcingWeightB0245 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `246`. Computed during
elaboration. -/
def forcingWeightA0246 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 246)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `246`. Computed during
elaboration. -/
def forcingWeightB0246 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 246)

/-- The stored weights of the row `246` pass the kernel test. -/
theorem forcingWeight_check0246 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 246 forcingWeightA0246
      forcingWeightB0246 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `247`. Computed during
elaboration. -/
def forcingWeightA0247 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 247)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `247`. Computed during
elaboration. -/
def forcingWeightB0247 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 247)

/-- The stored weights of the row `247` pass the kernel test. -/
theorem forcingWeight_check0247 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 247 forcingWeightA0247
      forcingWeightB0247 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `248`. Computed during
elaboration. -/
def forcingWeightA0248 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 248)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `248`. Computed during
elaboration. -/
def forcingWeightB0248 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 248)

/-- The stored weights of the row `248` pass the kernel test. -/
theorem forcingWeight_check0248 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 248 forcingWeightA0248
      forcingWeightB0248 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `249`. Computed during
elaboration. -/
def forcingWeightA0249 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 249)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `249`. Computed during
elaboration. -/
def forcingWeightB0249 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 249)

/-- The stored weights of the row `249` pass the kernel test. -/
theorem forcingWeight_check0249 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 249 forcingWeightA0249
      forcingWeightB0249 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `250`. Computed during
elaboration. -/
def forcingWeightA0250 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 250)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `250`. Computed during
elaboration. -/
def forcingWeightB0250 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 250)

/-- The stored weights of the row `250` pass the kernel test. -/
theorem forcingWeight_check0250 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 250 forcingWeightA0250
      forcingWeightB0250 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `251`. Computed during
elaboration. -/
def forcingWeightA0251 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 251)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `251`. Computed during
elaboration. -/
def forcingWeightB0251 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 251)

/-- The stored weights of the row `251` pass the kernel test. -/
theorem forcingWeight_check0251 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 251 forcingWeightA0251
      forcingWeightB0251 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `252`. Computed during
elaboration. -/
def forcingWeightA0252 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 252)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `252`. Computed during
elaboration. -/
def forcingWeightB0252 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 252)

/-- The stored weights of the row `252` pass the kernel test. -/
theorem forcingWeight_check0252 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 252 forcingWeightA0252
      forcingWeightB0252 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `253`. Computed during
elaboration. -/
def forcingWeightA0253 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 253)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `253`. Computed during
elaboration. -/
def forcingWeightB0253 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 253)

/-- The stored weights of the row `253` pass the kernel test. -/
theorem forcingWeight_check0253 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 253 forcingWeightA0253
      forcingWeightB0253 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `254`. Computed during
elaboration. -/
def forcingWeightA0254 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 254)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `254`. Computed during
elaboration. -/
def forcingWeightB0254 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 254)

/-- The stored weights of the row `254` pass the kernel test. -/
theorem forcingWeight_check0254 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 254 forcingWeightA0254
      forcingWeightB0254 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `255`. Computed during
elaboration. -/
def forcingWeightA0255 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 255)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `255`. Computed during
elaboration. -/
def forcingWeightB0255 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 255)

/-- The stored weights of the row `255` pass the kernel test. -/
theorem forcingWeight_check0255 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 255 forcingWeightA0255
      forcingWeightB0255 = true := by
  cega

/-- The stored numerators `a` of the rows `224` to `255`. -/
def forcingWeightAs07 : List ℕ := [
  forcingWeightA0224, forcingWeightA0225, forcingWeightA0226, forcingWeightA0227,
  forcingWeightA0228, forcingWeightA0229, forcingWeightA0230, forcingWeightA0231,
  forcingWeightA0232, forcingWeightA0233, forcingWeightA0234, forcingWeightA0235,
  forcingWeightA0236, forcingWeightA0237, forcingWeightA0238, forcingWeightA0239,
  forcingWeightA0240, forcingWeightA0241, forcingWeightA0242, forcingWeightA0243,
  forcingWeightA0244, forcingWeightA0245, forcingWeightA0246, forcingWeightA0247,
  forcingWeightA0248, forcingWeightA0249, forcingWeightA0250, forcingWeightA0251,
  forcingWeightA0252, forcingWeightA0253, forcingWeightA0254, forcingWeightA0255]

/-- The stored numerators `b` of the rows `224` to `255`. -/
def forcingWeightBs07 : List ℕ := [
  forcingWeightB0224, forcingWeightB0225, forcingWeightB0226, forcingWeightB0227,
  forcingWeightB0228, forcingWeightB0229, forcingWeightB0230, forcingWeightB0231,
  forcingWeightB0232, forcingWeightB0233, forcingWeightB0234, forcingWeightB0235,
  forcingWeightB0236, forcingWeightB0237, forcingWeightB0238, forcingWeightB0239,
  forcingWeightB0240, forcingWeightB0241, forcingWeightB0242, forcingWeightB0243,
  forcingWeightB0244, forcingWeightB0245, forcingWeightB0246, forcingWeightB0247,
  forcingWeightB0248, forcingWeightB0249, forcingWeightB0250, forcingWeightB0251,
  forcingWeightB0252, forcingWeightB0253, forcingWeightB0254, forcingWeightB0255]

/-- The rows `224` to `255` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check07 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (224 + r)
      (forcingWeightAs07.getD r 0) (forcingWeightBs07.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0224
  · exact forcingWeight_check0225
  · exact forcingWeight_check0226
  · exact forcingWeight_check0227
  · exact forcingWeight_check0228
  · exact forcingWeight_check0229
  · exact forcingWeight_check0230
  · exact forcingWeight_check0231
  · exact forcingWeight_check0232
  · exact forcingWeight_check0233
  · exact forcingWeight_check0234
  · exact forcingWeight_check0235
  · exact forcingWeight_check0236
  · exact forcingWeight_check0237
  · exact forcingWeight_check0238
  · exact forcingWeight_check0239
  · exact forcingWeight_check0240
  · exact forcingWeight_check0241
  · exact forcingWeight_check0242
  · exact forcingWeight_check0243
  · exact forcingWeight_check0244
  · exact forcingWeight_check0245
  · exact forcingWeight_check0246
  · exact forcingWeight_check0247
  · exact forcingWeight_check0248
  · exact forcingWeight_check0249
  · exact forcingWeight_check0250
  · exact forcingWeight_check0251
  · exact forcingWeight_check0252
  · exact forcingWeight_check0253
  · exact forcingWeight_check0254
  · exact forcingWeight_check0255

end NavierStokes.Nonuniqueness.Exact.November
