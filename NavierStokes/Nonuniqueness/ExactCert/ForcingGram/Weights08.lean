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
# The weights of the rows `256` to `287` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `256` to `287`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0256` to `forcingWeightA0287`, `forcingWeightB0256` to
  `forcingWeightB0287`: the stored numerators.
* `forcingWeight_check0256` to `forcingWeight_check0287`: the rows pass the test.
* `forcingWeightAs08`, `forcingWeightBs08`, `forcingWeights_check08`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `256`. Computed during
elaboration. -/
def forcingWeightA0256 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 256)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `256`. Computed during
elaboration. -/
def forcingWeightB0256 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 256)

/-- The stored weights of the row `256` pass the kernel test. -/
theorem forcingWeight_check0256 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 256 forcingWeightA0256
      forcingWeightB0256 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `257`. Computed during
elaboration. -/
def forcingWeightA0257 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 257)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `257`. Computed during
elaboration. -/
def forcingWeightB0257 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 257)

/-- The stored weights of the row `257` pass the kernel test. -/
theorem forcingWeight_check0257 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 257 forcingWeightA0257
      forcingWeightB0257 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `258`. Computed during
elaboration. -/
def forcingWeightA0258 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 258)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `258`. Computed during
elaboration. -/
def forcingWeightB0258 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 258)

/-- The stored weights of the row `258` pass the kernel test. -/
theorem forcingWeight_check0258 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 258 forcingWeightA0258
      forcingWeightB0258 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `259`. Computed during
elaboration. -/
def forcingWeightA0259 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 259)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `259`. Computed during
elaboration. -/
def forcingWeightB0259 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 259)

/-- The stored weights of the row `259` pass the kernel test. -/
theorem forcingWeight_check0259 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 259 forcingWeightA0259
      forcingWeightB0259 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `260`. Computed during
elaboration. -/
def forcingWeightA0260 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 260)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `260`. Computed during
elaboration. -/
def forcingWeightB0260 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 260)

/-- The stored weights of the row `260` pass the kernel test. -/
theorem forcingWeight_check0260 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 260 forcingWeightA0260
      forcingWeightB0260 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `261`. Computed during
elaboration. -/
def forcingWeightA0261 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 261)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `261`. Computed during
elaboration. -/
def forcingWeightB0261 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 261)

/-- The stored weights of the row `261` pass the kernel test. -/
theorem forcingWeight_check0261 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 261 forcingWeightA0261
      forcingWeightB0261 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `262`. Computed during
elaboration. -/
def forcingWeightA0262 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 262)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `262`. Computed during
elaboration. -/
def forcingWeightB0262 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 262)

/-- The stored weights of the row `262` pass the kernel test. -/
theorem forcingWeight_check0262 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 262 forcingWeightA0262
      forcingWeightB0262 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `263`. Computed during
elaboration. -/
def forcingWeightA0263 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 263)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `263`. Computed during
elaboration. -/
def forcingWeightB0263 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 263)

/-- The stored weights of the row `263` pass the kernel test. -/
theorem forcingWeight_check0263 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 263 forcingWeightA0263
      forcingWeightB0263 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `264`. Computed during
elaboration. -/
def forcingWeightA0264 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 264)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `264`. Computed during
elaboration. -/
def forcingWeightB0264 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 264)

/-- The stored weights of the row `264` pass the kernel test. -/
theorem forcingWeight_check0264 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 264 forcingWeightA0264
      forcingWeightB0264 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `265`. Computed during
elaboration. -/
def forcingWeightA0265 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 265)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `265`. Computed during
elaboration. -/
def forcingWeightB0265 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 265)

/-- The stored weights of the row `265` pass the kernel test. -/
theorem forcingWeight_check0265 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 265 forcingWeightA0265
      forcingWeightB0265 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `266`. Computed during
elaboration. -/
def forcingWeightA0266 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 266)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `266`. Computed during
elaboration. -/
def forcingWeightB0266 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 266)

/-- The stored weights of the row `266` pass the kernel test. -/
theorem forcingWeight_check0266 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 266 forcingWeightA0266
      forcingWeightB0266 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `267`. Computed during
elaboration. -/
def forcingWeightA0267 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 267)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `267`. Computed during
elaboration. -/
def forcingWeightB0267 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 267)

/-- The stored weights of the row `267` pass the kernel test. -/
theorem forcingWeight_check0267 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 267 forcingWeightA0267
      forcingWeightB0267 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `268`. Computed during
elaboration. -/
def forcingWeightA0268 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 268)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `268`. Computed during
elaboration. -/
def forcingWeightB0268 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 268)

/-- The stored weights of the row `268` pass the kernel test. -/
theorem forcingWeight_check0268 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 268 forcingWeightA0268
      forcingWeightB0268 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `269`. Computed during
elaboration. -/
def forcingWeightA0269 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 269)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `269`. Computed during
elaboration. -/
def forcingWeightB0269 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 269)

/-- The stored weights of the row `269` pass the kernel test. -/
theorem forcingWeight_check0269 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 269 forcingWeightA0269
      forcingWeightB0269 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `270`. Computed during
elaboration. -/
def forcingWeightA0270 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 270)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `270`. Computed during
elaboration. -/
def forcingWeightB0270 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 270)

/-- The stored weights of the row `270` pass the kernel test. -/
theorem forcingWeight_check0270 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 270 forcingWeightA0270
      forcingWeightB0270 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `271`. Computed during
elaboration. -/
def forcingWeightA0271 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 271)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `271`. Computed during
elaboration. -/
def forcingWeightB0271 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 271)

/-- The stored weights of the row `271` pass the kernel test. -/
theorem forcingWeight_check0271 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 271 forcingWeightA0271
      forcingWeightB0271 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `272`. Computed during
elaboration. -/
def forcingWeightA0272 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 272)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `272`. Computed during
elaboration. -/
def forcingWeightB0272 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 272)

/-- The stored weights of the row `272` pass the kernel test. -/
theorem forcingWeight_check0272 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 272 forcingWeightA0272
      forcingWeightB0272 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `273`. Computed during
elaboration. -/
def forcingWeightA0273 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 273)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `273`. Computed during
elaboration. -/
def forcingWeightB0273 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 273)

/-- The stored weights of the row `273` pass the kernel test. -/
theorem forcingWeight_check0273 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 273 forcingWeightA0273
      forcingWeightB0273 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `274`. Computed during
elaboration. -/
def forcingWeightA0274 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 274)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `274`. Computed during
elaboration. -/
def forcingWeightB0274 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 274)

/-- The stored weights of the row `274` pass the kernel test. -/
theorem forcingWeight_check0274 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 274 forcingWeightA0274
      forcingWeightB0274 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `275`. Computed during
elaboration. -/
def forcingWeightA0275 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 275)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `275`. Computed during
elaboration. -/
def forcingWeightB0275 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 275)

/-- The stored weights of the row `275` pass the kernel test. -/
theorem forcingWeight_check0275 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 275 forcingWeightA0275
      forcingWeightB0275 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `276`. Computed during
elaboration. -/
def forcingWeightA0276 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 276)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `276`. Computed during
elaboration. -/
def forcingWeightB0276 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 276)

/-- The stored weights of the row `276` pass the kernel test. -/
theorem forcingWeight_check0276 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 276 forcingWeightA0276
      forcingWeightB0276 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `277`. Computed during
elaboration. -/
def forcingWeightA0277 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 277)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `277`. Computed during
elaboration. -/
def forcingWeightB0277 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 277)

/-- The stored weights of the row `277` pass the kernel test. -/
theorem forcingWeight_check0277 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 277 forcingWeightA0277
      forcingWeightB0277 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `278`. Computed during
elaboration. -/
def forcingWeightA0278 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 278)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `278`. Computed during
elaboration. -/
def forcingWeightB0278 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 278)

/-- The stored weights of the row `278` pass the kernel test. -/
theorem forcingWeight_check0278 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 278 forcingWeightA0278
      forcingWeightB0278 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `279`. Computed during
elaboration. -/
def forcingWeightA0279 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 279)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `279`. Computed during
elaboration. -/
def forcingWeightB0279 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 279)

/-- The stored weights of the row `279` pass the kernel test. -/
theorem forcingWeight_check0279 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 279 forcingWeightA0279
      forcingWeightB0279 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `280`. Computed during
elaboration. -/
def forcingWeightA0280 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 280)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `280`. Computed during
elaboration. -/
def forcingWeightB0280 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 280)

/-- The stored weights of the row `280` pass the kernel test. -/
theorem forcingWeight_check0280 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 280 forcingWeightA0280
      forcingWeightB0280 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `281`. Computed during
elaboration. -/
def forcingWeightA0281 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 281)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `281`. Computed during
elaboration. -/
def forcingWeightB0281 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 281)

/-- The stored weights of the row `281` pass the kernel test. -/
theorem forcingWeight_check0281 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 281 forcingWeightA0281
      forcingWeightB0281 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `282`. Computed during
elaboration. -/
def forcingWeightA0282 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 282)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `282`. Computed during
elaboration. -/
def forcingWeightB0282 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 282)

/-- The stored weights of the row `282` pass the kernel test. -/
theorem forcingWeight_check0282 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 282 forcingWeightA0282
      forcingWeightB0282 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `283`. Computed during
elaboration. -/
def forcingWeightA0283 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 283)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `283`. Computed during
elaboration. -/
def forcingWeightB0283 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 283)

/-- The stored weights of the row `283` pass the kernel test. -/
theorem forcingWeight_check0283 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 283 forcingWeightA0283
      forcingWeightB0283 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `284`. Computed during
elaboration. -/
def forcingWeightA0284 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 284)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `284`. Computed during
elaboration. -/
def forcingWeightB0284 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 284)

/-- The stored weights of the row `284` pass the kernel test. -/
theorem forcingWeight_check0284 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 284 forcingWeightA0284
      forcingWeightB0284 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `285`. Computed during
elaboration. -/
def forcingWeightA0285 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 285)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `285`. Computed during
elaboration. -/
def forcingWeightB0285 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 285)

/-- The stored weights of the row `285` pass the kernel test. -/
theorem forcingWeight_check0285 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 285 forcingWeightA0285
      forcingWeightB0285 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `286`. Computed during
elaboration. -/
def forcingWeightA0286 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 286)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `286`. Computed during
elaboration. -/
def forcingWeightB0286 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 286)

/-- The stored weights of the row `286` pass the kernel test. -/
theorem forcingWeight_check0286 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 286 forcingWeightA0286
      forcingWeightB0286 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `287`. Computed during
elaboration. -/
def forcingWeightA0287 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 287)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `287`. Computed during
elaboration. -/
def forcingWeightB0287 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 287)

/-- The stored weights of the row `287` pass the kernel test. -/
theorem forcingWeight_check0287 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 287 forcingWeightA0287
      forcingWeightB0287 = true := by
  cega

/-- The stored numerators `a` of the rows `256` to `287`. -/
def forcingWeightAs08 : List ℕ := [
  forcingWeightA0256, forcingWeightA0257, forcingWeightA0258, forcingWeightA0259,
  forcingWeightA0260, forcingWeightA0261, forcingWeightA0262, forcingWeightA0263,
  forcingWeightA0264, forcingWeightA0265, forcingWeightA0266, forcingWeightA0267,
  forcingWeightA0268, forcingWeightA0269, forcingWeightA0270, forcingWeightA0271,
  forcingWeightA0272, forcingWeightA0273, forcingWeightA0274, forcingWeightA0275,
  forcingWeightA0276, forcingWeightA0277, forcingWeightA0278, forcingWeightA0279,
  forcingWeightA0280, forcingWeightA0281, forcingWeightA0282, forcingWeightA0283,
  forcingWeightA0284, forcingWeightA0285, forcingWeightA0286, forcingWeightA0287]

/-- The stored numerators `b` of the rows `256` to `287`. -/
def forcingWeightBs08 : List ℕ := [
  forcingWeightB0256, forcingWeightB0257, forcingWeightB0258, forcingWeightB0259,
  forcingWeightB0260, forcingWeightB0261, forcingWeightB0262, forcingWeightB0263,
  forcingWeightB0264, forcingWeightB0265, forcingWeightB0266, forcingWeightB0267,
  forcingWeightB0268, forcingWeightB0269, forcingWeightB0270, forcingWeightB0271,
  forcingWeightB0272, forcingWeightB0273, forcingWeightB0274, forcingWeightB0275,
  forcingWeightB0276, forcingWeightB0277, forcingWeightB0278, forcingWeightB0279,
  forcingWeightB0280, forcingWeightB0281, forcingWeightB0282, forcingWeightB0283,
  forcingWeightB0284, forcingWeightB0285, forcingWeightB0286, forcingWeightB0287]

/-- The rows `256` to `287` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check08 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (256 + r)
      (forcingWeightAs08.getD r 0) (forcingWeightBs08.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0256
  · exact forcingWeight_check0257
  · exact forcingWeight_check0258
  · exact forcingWeight_check0259
  · exact forcingWeight_check0260
  · exact forcingWeight_check0261
  · exact forcingWeight_check0262
  · exact forcingWeight_check0263
  · exact forcingWeight_check0264
  · exact forcingWeight_check0265
  · exact forcingWeight_check0266
  · exact forcingWeight_check0267
  · exact forcingWeight_check0268
  · exact forcingWeight_check0269
  · exact forcingWeight_check0270
  · exact forcingWeight_check0271
  · exact forcingWeight_check0272
  · exact forcingWeight_check0273
  · exact forcingWeight_check0274
  · exact forcingWeight_check0275
  · exact forcingWeight_check0276
  · exact forcingWeight_check0277
  · exact forcingWeight_check0278
  · exact forcingWeight_check0279
  · exact forcingWeight_check0280
  · exact forcingWeight_check0281
  · exact forcingWeight_check0282
  · exact forcingWeight_check0283
  · exact forcingWeight_check0284
  · exact forcingWeight_check0285
  · exact forcingWeight_check0286
  · exact forcingWeight_check0287

end NavierStokes.Nonuniqueness.Exact.November
