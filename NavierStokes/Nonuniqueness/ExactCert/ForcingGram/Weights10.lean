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
# The weights of the rows `320` to `351` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `320` to `351`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0320` to `forcingWeightA0351`, `forcingWeightB0320` to
  `forcingWeightB0351`: the stored numerators.
* `forcingWeight_check0320` to `forcingWeight_check0351`: the rows pass the test.
* `forcingWeightAs10`, `forcingWeightBs10`, `forcingWeights_check10`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `320`. Computed during
elaboration. -/
def forcingWeightA0320 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 320)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `320`. Computed during
elaboration. -/
def forcingWeightB0320 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 320)

/-- The stored weights of the row `320` pass the kernel test. -/
theorem forcingWeight_check0320 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 320 forcingWeightA0320
      forcingWeightB0320 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `321`. Computed during
elaboration. -/
def forcingWeightA0321 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 321)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `321`. Computed during
elaboration. -/
def forcingWeightB0321 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 321)

/-- The stored weights of the row `321` pass the kernel test. -/
theorem forcingWeight_check0321 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 321 forcingWeightA0321
      forcingWeightB0321 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `322`. Computed during
elaboration. -/
def forcingWeightA0322 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 322)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `322`. Computed during
elaboration. -/
def forcingWeightB0322 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 322)

/-- The stored weights of the row `322` pass the kernel test. -/
theorem forcingWeight_check0322 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 322 forcingWeightA0322
      forcingWeightB0322 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `323`. Computed during
elaboration. -/
def forcingWeightA0323 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 323)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `323`. Computed during
elaboration. -/
def forcingWeightB0323 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 323)

/-- The stored weights of the row `323` pass the kernel test. -/
theorem forcingWeight_check0323 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 323 forcingWeightA0323
      forcingWeightB0323 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `324`. Computed during
elaboration. -/
def forcingWeightA0324 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 324)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `324`. Computed during
elaboration. -/
def forcingWeightB0324 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 324)

/-- The stored weights of the row `324` pass the kernel test. -/
theorem forcingWeight_check0324 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 324 forcingWeightA0324
      forcingWeightB0324 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `325`. Computed during
elaboration. -/
def forcingWeightA0325 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 325)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `325`. Computed during
elaboration. -/
def forcingWeightB0325 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 325)

/-- The stored weights of the row `325` pass the kernel test. -/
theorem forcingWeight_check0325 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 325 forcingWeightA0325
      forcingWeightB0325 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `326`. Computed during
elaboration. -/
def forcingWeightA0326 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 326)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `326`. Computed during
elaboration. -/
def forcingWeightB0326 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 326)

/-- The stored weights of the row `326` pass the kernel test. -/
theorem forcingWeight_check0326 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 326 forcingWeightA0326
      forcingWeightB0326 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `327`. Computed during
elaboration. -/
def forcingWeightA0327 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 327)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `327`. Computed during
elaboration. -/
def forcingWeightB0327 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 327)

/-- The stored weights of the row `327` pass the kernel test. -/
theorem forcingWeight_check0327 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 327 forcingWeightA0327
      forcingWeightB0327 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `328`. Computed during
elaboration. -/
def forcingWeightA0328 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 328)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `328`. Computed during
elaboration. -/
def forcingWeightB0328 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 328)

/-- The stored weights of the row `328` pass the kernel test. -/
theorem forcingWeight_check0328 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 328 forcingWeightA0328
      forcingWeightB0328 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `329`. Computed during
elaboration. -/
def forcingWeightA0329 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 329)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `329`. Computed during
elaboration. -/
def forcingWeightB0329 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 329)

/-- The stored weights of the row `329` pass the kernel test. -/
theorem forcingWeight_check0329 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 329 forcingWeightA0329
      forcingWeightB0329 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `330`. Computed during
elaboration. -/
def forcingWeightA0330 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 330)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `330`. Computed during
elaboration. -/
def forcingWeightB0330 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 330)

/-- The stored weights of the row `330` pass the kernel test. -/
theorem forcingWeight_check0330 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 330 forcingWeightA0330
      forcingWeightB0330 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `331`. Computed during
elaboration. -/
def forcingWeightA0331 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 331)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `331`. Computed during
elaboration. -/
def forcingWeightB0331 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 331)

/-- The stored weights of the row `331` pass the kernel test. -/
theorem forcingWeight_check0331 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 331 forcingWeightA0331
      forcingWeightB0331 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `332`. Computed during
elaboration. -/
def forcingWeightA0332 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 332)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `332`. Computed during
elaboration. -/
def forcingWeightB0332 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 332)

/-- The stored weights of the row `332` pass the kernel test. -/
theorem forcingWeight_check0332 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 332 forcingWeightA0332
      forcingWeightB0332 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `333`. Computed during
elaboration. -/
def forcingWeightA0333 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 333)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `333`. Computed during
elaboration. -/
def forcingWeightB0333 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 333)

/-- The stored weights of the row `333` pass the kernel test. -/
theorem forcingWeight_check0333 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 333 forcingWeightA0333
      forcingWeightB0333 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `334`. Computed during
elaboration. -/
def forcingWeightA0334 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 334)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `334`. Computed during
elaboration. -/
def forcingWeightB0334 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 334)

/-- The stored weights of the row `334` pass the kernel test. -/
theorem forcingWeight_check0334 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 334 forcingWeightA0334
      forcingWeightB0334 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `335`. Computed during
elaboration. -/
def forcingWeightA0335 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 335)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `335`. Computed during
elaboration. -/
def forcingWeightB0335 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 335)

/-- The stored weights of the row `335` pass the kernel test. -/
theorem forcingWeight_check0335 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 335 forcingWeightA0335
      forcingWeightB0335 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `336`. Computed during
elaboration. -/
def forcingWeightA0336 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 336)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `336`. Computed during
elaboration. -/
def forcingWeightB0336 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 336)

/-- The stored weights of the row `336` pass the kernel test. -/
theorem forcingWeight_check0336 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 336 forcingWeightA0336
      forcingWeightB0336 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `337`. Computed during
elaboration. -/
def forcingWeightA0337 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 337)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `337`. Computed during
elaboration. -/
def forcingWeightB0337 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 337)

/-- The stored weights of the row `337` pass the kernel test. -/
theorem forcingWeight_check0337 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 337 forcingWeightA0337
      forcingWeightB0337 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `338`. Computed during
elaboration. -/
def forcingWeightA0338 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 338)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `338`. Computed during
elaboration. -/
def forcingWeightB0338 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 338)

/-- The stored weights of the row `338` pass the kernel test. -/
theorem forcingWeight_check0338 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 338 forcingWeightA0338
      forcingWeightB0338 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `339`. Computed during
elaboration. -/
def forcingWeightA0339 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 339)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `339`. Computed during
elaboration. -/
def forcingWeightB0339 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 339)

/-- The stored weights of the row `339` pass the kernel test. -/
theorem forcingWeight_check0339 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 339 forcingWeightA0339
      forcingWeightB0339 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `340`. Computed during
elaboration. -/
def forcingWeightA0340 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 340)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `340`. Computed during
elaboration. -/
def forcingWeightB0340 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 340)

/-- The stored weights of the row `340` pass the kernel test. -/
theorem forcingWeight_check0340 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 340 forcingWeightA0340
      forcingWeightB0340 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `341`. Computed during
elaboration. -/
def forcingWeightA0341 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 341)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `341`. Computed during
elaboration. -/
def forcingWeightB0341 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 341)

/-- The stored weights of the row `341` pass the kernel test. -/
theorem forcingWeight_check0341 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 341 forcingWeightA0341
      forcingWeightB0341 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `342`. Computed during
elaboration. -/
def forcingWeightA0342 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 342)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `342`. Computed during
elaboration. -/
def forcingWeightB0342 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 342)

/-- The stored weights of the row `342` pass the kernel test. -/
theorem forcingWeight_check0342 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 342 forcingWeightA0342
      forcingWeightB0342 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `343`. Computed during
elaboration. -/
def forcingWeightA0343 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 343)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `343`. Computed during
elaboration. -/
def forcingWeightB0343 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 343)

/-- The stored weights of the row `343` pass the kernel test. -/
theorem forcingWeight_check0343 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 343 forcingWeightA0343
      forcingWeightB0343 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `344`. Computed during
elaboration. -/
def forcingWeightA0344 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 344)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `344`. Computed during
elaboration. -/
def forcingWeightB0344 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 344)

/-- The stored weights of the row `344` pass the kernel test. -/
theorem forcingWeight_check0344 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 344 forcingWeightA0344
      forcingWeightB0344 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `345`. Computed during
elaboration. -/
def forcingWeightA0345 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 345)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `345`. Computed during
elaboration. -/
def forcingWeightB0345 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 345)

/-- The stored weights of the row `345` pass the kernel test. -/
theorem forcingWeight_check0345 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 345 forcingWeightA0345
      forcingWeightB0345 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `346`. Computed during
elaboration. -/
def forcingWeightA0346 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 346)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `346`. Computed during
elaboration. -/
def forcingWeightB0346 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 346)

/-- The stored weights of the row `346` pass the kernel test. -/
theorem forcingWeight_check0346 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 346 forcingWeightA0346
      forcingWeightB0346 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `347`. Computed during
elaboration. -/
def forcingWeightA0347 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 347)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `347`. Computed during
elaboration. -/
def forcingWeightB0347 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 347)

/-- The stored weights of the row `347` pass the kernel test. -/
theorem forcingWeight_check0347 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 347 forcingWeightA0347
      forcingWeightB0347 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `348`. Computed during
elaboration. -/
def forcingWeightA0348 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 348)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `348`. Computed during
elaboration. -/
def forcingWeightB0348 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 348)

/-- The stored weights of the row `348` pass the kernel test. -/
theorem forcingWeight_check0348 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 348 forcingWeightA0348
      forcingWeightB0348 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `349`. Computed during
elaboration. -/
def forcingWeightA0349 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 349)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `349`. Computed during
elaboration. -/
def forcingWeightB0349 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 349)

/-- The stored weights of the row `349` pass the kernel test. -/
theorem forcingWeight_check0349 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 349 forcingWeightA0349
      forcingWeightB0349 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `350`. Computed during
elaboration. -/
def forcingWeightA0350 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 350)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `350`. Computed during
elaboration. -/
def forcingWeightB0350 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 350)

/-- The stored weights of the row `350` pass the kernel test. -/
theorem forcingWeight_check0350 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 350 forcingWeightA0350
      forcingWeightB0350 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `351`. Computed during
elaboration. -/
def forcingWeightA0351 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 351)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `351`. Computed during
elaboration. -/
def forcingWeightB0351 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 351)

/-- The stored weights of the row `351` pass the kernel test. -/
theorem forcingWeight_check0351 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 351 forcingWeightA0351
      forcingWeightB0351 = true := by
  cega

/-- The stored numerators `a` of the rows `320` to `351`. -/
def forcingWeightAs10 : List ℕ := [
  forcingWeightA0320, forcingWeightA0321, forcingWeightA0322, forcingWeightA0323,
  forcingWeightA0324, forcingWeightA0325, forcingWeightA0326, forcingWeightA0327,
  forcingWeightA0328, forcingWeightA0329, forcingWeightA0330, forcingWeightA0331,
  forcingWeightA0332, forcingWeightA0333, forcingWeightA0334, forcingWeightA0335,
  forcingWeightA0336, forcingWeightA0337, forcingWeightA0338, forcingWeightA0339,
  forcingWeightA0340, forcingWeightA0341, forcingWeightA0342, forcingWeightA0343,
  forcingWeightA0344, forcingWeightA0345, forcingWeightA0346, forcingWeightA0347,
  forcingWeightA0348, forcingWeightA0349, forcingWeightA0350, forcingWeightA0351]

/-- The stored numerators `b` of the rows `320` to `351`. -/
def forcingWeightBs10 : List ℕ := [
  forcingWeightB0320, forcingWeightB0321, forcingWeightB0322, forcingWeightB0323,
  forcingWeightB0324, forcingWeightB0325, forcingWeightB0326, forcingWeightB0327,
  forcingWeightB0328, forcingWeightB0329, forcingWeightB0330, forcingWeightB0331,
  forcingWeightB0332, forcingWeightB0333, forcingWeightB0334, forcingWeightB0335,
  forcingWeightB0336, forcingWeightB0337, forcingWeightB0338, forcingWeightB0339,
  forcingWeightB0340, forcingWeightB0341, forcingWeightB0342, forcingWeightB0343,
  forcingWeightB0344, forcingWeightB0345, forcingWeightB0346, forcingWeightB0347,
  forcingWeightB0348, forcingWeightB0349, forcingWeightB0350, forcingWeightB0351]

/-- The rows `320` to `351` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check10 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (320 + r)
      (forcingWeightAs10.getD r 0) (forcingWeightBs10.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0320
  · exact forcingWeight_check0321
  · exact forcingWeight_check0322
  · exact forcingWeight_check0323
  · exact forcingWeight_check0324
  · exact forcingWeight_check0325
  · exact forcingWeight_check0326
  · exact forcingWeight_check0327
  · exact forcingWeight_check0328
  · exact forcingWeight_check0329
  · exact forcingWeight_check0330
  · exact forcingWeight_check0331
  · exact forcingWeight_check0332
  · exact forcingWeight_check0333
  · exact forcingWeight_check0334
  · exact forcingWeight_check0335
  · exact forcingWeight_check0336
  · exact forcingWeight_check0337
  · exact forcingWeight_check0338
  · exact forcingWeight_check0339
  · exact forcingWeight_check0340
  · exact forcingWeight_check0341
  · exact forcingWeight_check0342
  · exact forcingWeight_check0343
  · exact forcingWeight_check0344
  · exact forcingWeight_check0345
  · exact forcingWeight_check0346
  · exact forcingWeight_check0347
  · exact forcingWeight_check0348
  · exact forcingWeight_check0349
  · exact forcingWeight_check0350
  · exact forcingWeight_check0351

end NavierStokes.Nonuniqueness.Exact.November
