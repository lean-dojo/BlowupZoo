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
# The weights of the rows `352` to `383` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `352` to `383`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0352` to `forcingWeightA0383`, `forcingWeightB0352` to
  `forcingWeightB0383`: the stored numerators.
* `forcingWeight_check0352` to `forcingWeight_check0383`: the rows pass the test.
* `forcingWeightAs11`, `forcingWeightBs11`, `forcingWeights_check11`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `352`. Computed during
elaboration. -/
def forcingWeightA0352 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 352)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `352`. Computed during
elaboration. -/
def forcingWeightB0352 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 352)

/-- The stored weights of the row `352` pass the kernel test. -/
theorem forcingWeight_check0352 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 352 forcingWeightA0352
      forcingWeightB0352 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `353`. Computed during
elaboration. -/
def forcingWeightA0353 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 353)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `353`. Computed during
elaboration. -/
def forcingWeightB0353 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 353)

/-- The stored weights of the row `353` pass the kernel test. -/
theorem forcingWeight_check0353 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 353 forcingWeightA0353
      forcingWeightB0353 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `354`. Computed during
elaboration. -/
def forcingWeightA0354 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 354)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `354`. Computed during
elaboration. -/
def forcingWeightB0354 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 354)

/-- The stored weights of the row `354` pass the kernel test. -/
theorem forcingWeight_check0354 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 354 forcingWeightA0354
      forcingWeightB0354 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `355`. Computed during
elaboration. -/
def forcingWeightA0355 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 355)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `355`. Computed during
elaboration. -/
def forcingWeightB0355 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 355)

/-- The stored weights of the row `355` pass the kernel test. -/
theorem forcingWeight_check0355 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 355 forcingWeightA0355
      forcingWeightB0355 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `356`. Computed during
elaboration. -/
def forcingWeightA0356 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 356)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `356`. Computed during
elaboration. -/
def forcingWeightB0356 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 356)

/-- The stored weights of the row `356` pass the kernel test. -/
theorem forcingWeight_check0356 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 356 forcingWeightA0356
      forcingWeightB0356 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `357`. Computed during
elaboration. -/
def forcingWeightA0357 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 357)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `357`. Computed during
elaboration. -/
def forcingWeightB0357 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 357)

/-- The stored weights of the row `357` pass the kernel test. -/
theorem forcingWeight_check0357 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 357 forcingWeightA0357
      forcingWeightB0357 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `358`. Computed during
elaboration. -/
def forcingWeightA0358 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 358)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `358`. Computed during
elaboration. -/
def forcingWeightB0358 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 358)

/-- The stored weights of the row `358` pass the kernel test. -/
theorem forcingWeight_check0358 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 358 forcingWeightA0358
      forcingWeightB0358 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `359`. Computed during
elaboration. -/
def forcingWeightA0359 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 359)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `359`. Computed during
elaboration. -/
def forcingWeightB0359 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 359)

/-- The stored weights of the row `359` pass the kernel test. -/
theorem forcingWeight_check0359 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 359 forcingWeightA0359
      forcingWeightB0359 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `360`. Computed during
elaboration. -/
def forcingWeightA0360 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 360)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `360`. Computed during
elaboration. -/
def forcingWeightB0360 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 360)

/-- The stored weights of the row `360` pass the kernel test. -/
theorem forcingWeight_check0360 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 360 forcingWeightA0360
      forcingWeightB0360 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `361`. Computed during
elaboration. -/
def forcingWeightA0361 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 361)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `361`. Computed during
elaboration. -/
def forcingWeightB0361 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 361)

/-- The stored weights of the row `361` pass the kernel test. -/
theorem forcingWeight_check0361 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 361 forcingWeightA0361
      forcingWeightB0361 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `362`. Computed during
elaboration. -/
def forcingWeightA0362 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 362)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `362`. Computed during
elaboration. -/
def forcingWeightB0362 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 362)

/-- The stored weights of the row `362` pass the kernel test. -/
theorem forcingWeight_check0362 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 362 forcingWeightA0362
      forcingWeightB0362 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `363`. Computed during
elaboration. -/
def forcingWeightA0363 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 363)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `363`. Computed during
elaboration. -/
def forcingWeightB0363 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 363)

/-- The stored weights of the row `363` pass the kernel test. -/
theorem forcingWeight_check0363 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 363 forcingWeightA0363
      forcingWeightB0363 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `364`. Computed during
elaboration. -/
def forcingWeightA0364 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 364)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `364`. Computed during
elaboration. -/
def forcingWeightB0364 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 364)

/-- The stored weights of the row `364` pass the kernel test. -/
theorem forcingWeight_check0364 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 364 forcingWeightA0364
      forcingWeightB0364 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `365`. Computed during
elaboration. -/
def forcingWeightA0365 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 365)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `365`. Computed during
elaboration. -/
def forcingWeightB0365 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 365)

/-- The stored weights of the row `365` pass the kernel test. -/
theorem forcingWeight_check0365 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 365 forcingWeightA0365
      forcingWeightB0365 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `366`. Computed during
elaboration. -/
def forcingWeightA0366 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 366)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `366`. Computed during
elaboration. -/
def forcingWeightB0366 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 366)

/-- The stored weights of the row `366` pass the kernel test. -/
theorem forcingWeight_check0366 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 366 forcingWeightA0366
      forcingWeightB0366 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `367`. Computed during
elaboration. -/
def forcingWeightA0367 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 367)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `367`. Computed during
elaboration. -/
def forcingWeightB0367 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 367)

/-- The stored weights of the row `367` pass the kernel test. -/
theorem forcingWeight_check0367 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 367 forcingWeightA0367
      forcingWeightB0367 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `368`. Computed during
elaboration. -/
def forcingWeightA0368 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 368)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `368`. Computed during
elaboration. -/
def forcingWeightB0368 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 368)

/-- The stored weights of the row `368` pass the kernel test. -/
theorem forcingWeight_check0368 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 368 forcingWeightA0368
      forcingWeightB0368 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `369`. Computed during
elaboration. -/
def forcingWeightA0369 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 369)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `369`. Computed during
elaboration. -/
def forcingWeightB0369 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 369)

/-- The stored weights of the row `369` pass the kernel test. -/
theorem forcingWeight_check0369 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 369 forcingWeightA0369
      forcingWeightB0369 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `370`. Computed during
elaboration. -/
def forcingWeightA0370 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 370)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `370`. Computed during
elaboration. -/
def forcingWeightB0370 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 370)

/-- The stored weights of the row `370` pass the kernel test. -/
theorem forcingWeight_check0370 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 370 forcingWeightA0370
      forcingWeightB0370 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `371`. Computed during
elaboration. -/
def forcingWeightA0371 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 371)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `371`. Computed during
elaboration. -/
def forcingWeightB0371 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 371)

/-- The stored weights of the row `371` pass the kernel test. -/
theorem forcingWeight_check0371 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 371 forcingWeightA0371
      forcingWeightB0371 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `372`. Computed during
elaboration. -/
def forcingWeightA0372 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 372)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `372`. Computed during
elaboration. -/
def forcingWeightB0372 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 372)

/-- The stored weights of the row `372` pass the kernel test. -/
theorem forcingWeight_check0372 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 372 forcingWeightA0372
      forcingWeightB0372 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `373`. Computed during
elaboration. -/
def forcingWeightA0373 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 373)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `373`. Computed during
elaboration. -/
def forcingWeightB0373 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 373)

/-- The stored weights of the row `373` pass the kernel test. -/
theorem forcingWeight_check0373 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 373 forcingWeightA0373
      forcingWeightB0373 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `374`. Computed during
elaboration. -/
def forcingWeightA0374 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 374)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `374`. Computed during
elaboration. -/
def forcingWeightB0374 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 374)

/-- The stored weights of the row `374` pass the kernel test. -/
theorem forcingWeight_check0374 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 374 forcingWeightA0374
      forcingWeightB0374 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `375`. Computed during
elaboration. -/
def forcingWeightA0375 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 375)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `375`. Computed during
elaboration. -/
def forcingWeightB0375 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 375)

/-- The stored weights of the row `375` pass the kernel test. -/
theorem forcingWeight_check0375 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 375 forcingWeightA0375
      forcingWeightB0375 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `376`. Computed during
elaboration. -/
def forcingWeightA0376 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 376)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `376`. Computed during
elaboration. -/
def forcingWeightB0376 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 376)

/-- The stored weights of the row `376` pass the kernel test. -/
theorem forcingWeight_check0376 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 376 forcingWeightA0376
      forcingWeightB0376 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `377`. Computed during
elaboration. -/
def forcingWeightA0377 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 377)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `377`. Computed during
elaboration. -/
def forcingWeightB0377 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 377)

/-- The stored weights of the row `377` pass the kernel test. -/
theorem forcingWeight_check0377 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 377 forcingWeightA0377
      forcingWeightB0377 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `378`. Computed during
elaboration. -/
def forcingWeightA0378 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 378)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `378`. Computed during
elaboration. -/
def forcingWeightB0378 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 378)

/-- The stored weights of the row `378` pass the kernel test. -/
theorem forcingWeight_check0378 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 378 forcingWeightA0378
      forcingWeightB0378 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `379`. Computed during
elaboration. -/
def forcingWeightA0379 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 379)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `379`. Computed during
elaboration. -/
def forcingWeightB0379 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 379)

/-- The stored weights of the row `379` pass the kernel test. -/
theorem forcingWeight_check0379 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 379 forcingWeightA0379
      forcingWeightB0379 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `380`. Computed during
elaboration. -/
def forcingWeightA0380 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 380)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `380`. Computed during
elaboration. -/
def forcingWeightB0380 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 380)

/-- The stored weights of the row `380` pass the kernel test. -/
theorem forcingWeight_check0380 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 380 forcingWeightA0380
      forcingWeightB0380 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `381`. Computed during
elaboration. -/
def forcingWeightA0381 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 381)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `381`. Computed during
elaboration. -/
def forcingWeightB0381 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 381)

/-- The stored weights of the row `381` pass the kernel test. -/
theorem forcingWeight_check0381 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 381 forcingWeightA0381
      forcingWeightB0381 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `382`. Computed during
elaboration. -/
def forcingWeightA0382 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 382)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `382`. Computed during
elaboration. -/
def forcingWeightB0382 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 382)

/-- The stored weights of the row `382` pass the kernel test. -/
theorem forcingWeight_check0382 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 382 forcingWeightA0382
      forcingWeightB0382 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `383`. Computed during
elaboration. -/
def forcingWeightA0383 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 383)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `383`. Computed during
elaboration. -/
def forcingWeightB0383 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 383)

/-- The stored weights of the row `383` pass the kernel test. -/
theorem forcingWeight_check0383 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 383 forcingWeightA0383
      forcingWeightB0383 = true := by
  cega

/-- The stored numerators `a` of the rows `352` to `383`. -/
def forcingWeightAs11 : List ℕ := [
  forcingWeightA0352, forcingWeightA0353, forcingWeightA0354, forcingWeightA0355,
  forcingWeightA0356, forcingWeightA0357, forcingWeightA0358, forcingWeightA0359,
  forcingWeightA0360, forcingWeightA0361, forcingWeightA0362, forcingWeightA0363,
  forcingWeightA0364, forcingWeightA0365, forcingWeightA0366, forcingWeightA0367,
  forcingWeightA0368, forcingWeightA0369, forcingWeightA0370, forcingWeightA0371,
  forcingWeightA0372, forcingWeightA0373, forcingWeightA0374, forcingWeightA0375,
  forcingWeightA0376, forcingWeightA0377, forcingWeightA0378, forcingWeightA0379,
  forcingWeightA0380, forcingWeightA0381, forcingWeightA0382, forcingWeightA0383]

/-- The stored numerators `b` of the rows `352` to `383`. -/
def forcingWeightBs11 : List ℕ := [
  forcingWeightB0352, forcingWeightB0353, forcingWeightB0354, forcingWeightB0355,
  forcingWeightB0356, forcingWeightB0357, forcingWeightB0358, forcingWeightB0359,
  forcingWeightB0360, forcingWeightB0361, forcingWeightB0362, forcingWeightB0363,
  forcingWeightB0364, forcingWeightB0365, forcingWeightB0366, forcingWeightB0367,
  forcingWeightB0368, forcingWeightB0369, forcingWeightB0370, forcingWeightB0371,
  forcingWeightB0372, forcingWeightB0373, forcingWeightB0374, forcingWeightB0375,
  forcingWeightB0376, forcingWeightB0377, forcingWeightB0378, forcingWeightB0379,
  forcingWeightB0380, forcingWeightB0381, forcingWeightB0382, forcingWeightB0383]

/-- The rows `352` to `383` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check11 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (352 + r)
      (forcingWeightAs11.getD r 0) (forcingWeightBs11.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0352
  · exact forcingWeight_check0353
  · exact forcingWeight_check0354
  · exact forcingWeight_check0355
  · exact forcingWeight_check0356
  · exact forcingWeight_check0357
  · exact forcingWeight_check0358
  · exact forcingWeight_check0359
  · exact forcingWeight_check0360
  · exact forcingWeight_check0361
  · exact forcingWeight_check0362
  · exact forcingWeight_check0363
  · exact forcingWeight_check0364
  · exact forcingWeight_check0365
  · exact forcingWeight_check0366
  · exact forcingWeight_check0367
  · exact forcingWeight_check0368
  · exact forcingWeight_check0369
  · exact forcingWeight_check0370
  · exact forcingWeight_check0371
  · exact forcingWeight_check0372
  · exact forcingWeight_check0373
  · exact forcingWeight_check0374
  · exact forcingWeight_check0375
  · exact forcingWeight_check0376
  · exact forcingWeight_check0377
  · exact forcingWeight_check0378
  · exact forcingWeight_check0379
  · exact forcingWeight_check0380
  · exact forcingWeight_check0381
  · exact forcingWeight_check0382
  · exact forcingWeight_check0383

end NavierStokes.Nonuniqueness.Exact.November
