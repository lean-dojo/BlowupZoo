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
# The weights of the rows `288` to `319` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `288` to `319`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0288` to `forcingWeightA0319`, `forcingWeightB0288` to
  `forcingWeightB0319`: the stored numerators.
* `forcingWeight_check0288` to `forcingWeight_check0319`: the rows pass the test.
* `forcingWeightAs09`, `forcingWeightBs09`, `forcingWeights_check09`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `288`. Computed during
elaboration. -/
def forcingWeightA0288 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 288)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `288`. Computed during
elaboration. -/
def forcingWeightB0288 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 288)

/-- The stored weights of the row `288` pass the kernel test. -/
theorem forcingWeight_check0288 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 288 forcingWeightA0288
      forcingWeightB0288 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `289`. Computed during
elaboration. -/
def forcingWeightA0289 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 289)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `289`. Computed during
elaboration. -/
def forcingWeightB0289 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 289)

/-- The stored weights of the row `289` pass the kernel test. -/
theorem forcingWeight_check0289 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 289 forcingWeightA0289
      forcingWeightB0289 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `290`. Computed during
elaboration. -/
def forcingWeightA0290 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 290)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `290`. Computed during
elaboration. -/
def forcingWeightB0290 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 290)

/-- The stored weights of the row `290` pass the kernel test. -/
theorem forcingWeight_check0290 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 290 forcingWeightA0290
      forcingWeightB0290 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `291`. Computed during
elaboration. -/
def forcingWeightA0291 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 291)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `291`. Computed during
elaboration. -/
def forcingWeightB0291 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 291)

/-- The stored weights of the row `291` pass the kernel test. -/
theorem forcingWeight_check0291 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 291 forcingWeightA0291
      forcingWeightB0291 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `292`. Computed during
elaboration. -/
def forcingWeightA0292 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 292)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `292`. Computed during
elaboration. -/
def forcingWeightB0292 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 292)

/-- The stored weights of the row `292` pass the kernel test. -/
theorem forcingWeight_check0292 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 292 forcingWeightA0292
      forcingWeightB0292 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `293`. Computed during
elaboration. -/
def forcingWeightA0293 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 293)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `293`. Computed during
elaboration. -/
def forcingWeightB0293 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 293)

/-- The stored weights of the row `293` pass the kernel test. -/
theorem forcingWeight_check0293 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 293 forcingWeightA0293
      forcingWeightB0293 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `294`. Computed during
elaboration. -/
def forcingWeightA0294 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 294)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `294`. Computed during
elaboration. -/
def forcingWeightB0294 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 294)

/-- The stored weights of the row `294` pass the kernel test. -/
theorem forcingWeight_check0294 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 294 forcingWeightA0294
      forcingWeightB0294 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `295`. Computed during
elaboration. -/
def forcingWeightA0295 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 295)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `295`. Computed during
elaboration. -/
def forcingWeightB0295 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 295)

/-- The stored weights of the row `295` pass the kernel test. -/
theorem forcingWeight_check0295 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 295 forcingWeightA0295
      forcingWeightB0295 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `296`. Computed during
elaboration. -/
def forcingWeightA0296 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 296)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `296`. Computed during
elaboration. -/
def forcingWeightB0296 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 296)

/-- The stored weights of the row `296` pass the kernel test. -/
theorem forcingWeight_check0296 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 296 forcingWeightA0296
      forcingWeightB0296 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `297`. Computed during
elaboration. -/
def forcingWeightA0297 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 297)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `297`. Computed during
elaboration. -/
def forcingWeightB0297 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 297)

/-- The stored weights of the row `297` pass the kernel test. -/
theorem forcingWeight_check0297 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 297 forcingWeightA0297
      forcingWeightB0297 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `298`. Computed during
elaboration. -/
def forcingWeightA0298 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 298)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `298`. Computed during
elaboration. -/
def forcingWeightB0298 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 298)

/-- The stored weights of the row `298` pass the kernel test. -/
theorem forcingWeight_check0298 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 298 forcingWeightA0298
      forcingWeightB0298 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `299`. Computed during
elaboration. -/
def forcingWeightA0299 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 299)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `299`. Computed during
elaboration. -/
def forcingWeightB0299 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 299)

/-- The stored weights of the row `299` pass the kernel test. -/
theorem forcingWeight_check0299 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 299 forcingWeightA0299
      forcingWeightB0299 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `300`. Computed during
elaboration. -/
def forcingWeightA0300 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 300)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `300`. Computed during
elaboration. -/
def forcingWeightB0300 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 300)

/-- The stored weights of the row `300` pass the kernel test. -/
theorem forcingWeight_check0300 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 300 forcingWeightA0300
      forcingWeightB0300 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `301`. Computed during
elaboration. -/
def forcingWeightA0301 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 301)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `301`. Computed during
elaboration. -/
def forcingWeightB0301 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 301)

/-- The stored weights of the row `301` pass the kernel test. -/
theorem forcingWeight_check0301 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 301 forcingWeightA0301
      forcingWeightB0301 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `302`. Computed during
elaboration. -/
def forcingWeightA0302 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 302)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `302`. Computed during
elaboration. -/
def forcingWeightB0302 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 302)

/-- The stored weights of the row `302` pass the kernel test. -/
theorem forcingWeight_check0302 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 302 forcingWeightA0302
      forcingWeightB0302 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `303`. Computed during
elaboration. -/
def forcingWeightA0303 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 303)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `303`. Computed during
elaboration. -/
def forcingWeightB0303 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 303)

/-- The stored weights of the row `303` pass the kernel test. -/
theorem forcingWeight_check0303 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 303 forcingWeightA0303
      forcingWeightB0303 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `304`. Computed during
elaboration. -/
def forcingWeightA0304 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 304)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `304`. Computed during
elaboration. -/
def forcingWeightB0304 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 304)

/-- The stored weights of the row `304` pass the kernel test. -/
theorem forcingWeight_check0304 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 304 forcingWeightA0304
      forcingWeightB0304 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `305`. Computed during
elaboration. -/
def forcingWeightA0305 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 305)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `305`. Computed during
elaboration. -/
def forcingWeightB0305 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 305)

/-- The stored weights of the row `305` pass the kernel test. -/
theorem forcingWeight_check0305 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 305 forcingWeightA0305
      forcingWeightB0305 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `306`. Computed during
elaboration. -/
def forcingWeightA0306 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 306)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `306`. Computed during
elaboration. -/
def forcingWeightB0306 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 306)

/-- The stored weights of the row `306` pass the kernel test. -/
theorem forcingWeight_check0306 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 306 forcingWeightA0306
      forcingWeightB0306 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `307`. Computed during
elaboration. -/
def forcingWeightA0307 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 307)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `307`. Computed during
elaboration. -/
def forcingWeightB0307 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 307)

/-- The stored weights of the row `307` pass the kernel test. -/
theorem forcingWeight_check0307 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 307 forcingWeightA0307
      forcingWeightB0307 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `308`. Computed during
elaboration. -/
def forcingWeightA0308 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 308)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `308`. Computed during
elaboration. -/
def forcingWeightB0308 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 308)

/-- The stored weights of the row `308` pass the kernel test. -/
theorem forcingWeight_check0308 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 308 forcingWeightA0308
      forcingWeightB0308 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `309`. Computed during
elaboration. -/
def forcingWeightA0309 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 309)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `309`. Computed during
elaboration. -/
def forcingWeightB0309 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 309)

/-- The stored weights of the row `309` pass the kernel test. -/
theorem forcingWeight_check0309 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 309 forcingWeightA0309
      forcingWeightB0309 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `310`. Computed during
elaboration. -/
def forcingWeightA0310 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 310)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `310`. Computed during
elaboration. -/
def forcingWeightB0310 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 310)

/-- The stored weights of the row `310` pass the kernel test. -/
theorem forcingWeight_check0310 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 310 forcingWeightA0310
      forcingWeightB0310 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `311`. Computed during
elaboration. -/
def forcingWeightA0311 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 311)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `311`. Computed during
elaboration. -/
def forcingWeightB0311 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 311)

/-- The stored weights of the row `311` pass the kernel test. -/
theorem forcingWeight_check0311 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 311 forcingWeightA0311
      forcingWeightB0311 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `312`. Computed during
elaboration. -/
def forcingWeightA0312 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 312)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `312`. Computed during
elaboration. -/
def forcingWeightB0312 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 312)

/-- The stored weights of the row `312` pass the kernel test. -/
theorem forcingWeight_check0312 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 312 forcingWeightA0312
      forcingWeightB0312 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `313`. Computed during
elaboration. -/
def forcingWeightA0313 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 313)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `313`. Computed during
elaboration. -/
def forcingWeightB0313 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 313)

/-- The stored weights of the row `313` pass the kernel test. -/
theorem forcingWeight_check0313 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 313 forcingWeightA0313
      forcingWeightB0313 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `314`. Computed during
elaboration. -/
def forcingWeightA0314 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 314)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `314`. Computed during
elaboration. -/
def forcingWeightB0314 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 314)

/-- The stored weights of the row `314` pass the kernel test. -/
theorem forcingWeight_check0314 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 314 forcingWeightA0314
      forcingWeightB0314 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `315`. Computed during
elaboration. -/
def forcingWeightA0315 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 315)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `315`. Computed during
elaboration. -/
def forcingWeightB0315 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 315)

/-- The stored weights of the row `315` pass the kernel test. -/
theorem forcingWeight_check0315 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 315 forcingWeightA0315
      forcingWeightB0315 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `316`. Computed during
elaboration. -/
def forcingWeightA0316 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 316)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `316`. Computed during
elaboration. -/
def forcingWeightB0316 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 316)

/-- The stored weights of the row `316` pass the kernel test. -/
theorem forcingWeight_check0316 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 316 forcingWeightA0316
      forcingWeightB0316 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `317`. Computed during
elaboration. -/
def forcingWeightA0317 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 317)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `317`. Computed during
elaboration. -/
def forcingWeightB0317 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 317)

/-- The stored weights of the row `317` pass the kernel test. -/
theorem forcingWeight_check0317 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 317 forcingWeightA0317
      forcingWeightB0317 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `318`. Computed during
elaboration. -/
def forcingWeightA0318 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 318)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `318`. Computed during
elaboration. -/
def forcingWeightB0318 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 318)

/-- The stored weights of the row `318` pass the kernel test. -/
theorem forcingWeight_check0318 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 318 forcingWeightA0318
      forcingWeightB0318 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `319`. Computed during
elaboration. -/
def forcingWeightA0319 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 319)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `319`. Computed during
elaboration. -/
def forcingWeightB0319 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 319)

/-- The stored weights of the row `319` pass the kernel test. -/
theorem forcingWeight_check0319 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 319 forcingWeightA0319
      forcingWeightB0319 = true := by
  cega

/-- The stored numerators `a` of the rows `288` to `319`. -/
def forcingWeightAs09 : List ℕ := [
  forcingWeightA0288, forcingWeightA0289, forcingWeightA0290, forcingWeightA0291,
  forcingWeightA0292, forcingWeightA0293, forcingWeightA0294, forcingWeightA0295,
  forcingWeightA0296, forcingWeightA0297, forcingWeightA0298, forcingWeightA0299,
  forcingWeightA0300, forcingWeightA0301, forcingWeightA0302, forcingWeightA0303,
  forcingWeightA0304, forcingWeightA0305, forcingWeightA0306, forcingWeightA0307,
  forcingWeightA0308, forcingWeightA0309, forcingWeightA0310, forcingWeightA0311,
  forcingWeightA0312, forcingWeightA0313, forcingWeightA0314, forcingWeightA0315,
  forcingWeightA0316, forcingWeightA0317, forcingWeightA0318, forcingWeightA0319]

/-- The stored numerators `b` of the rows `288` to `319`. -/
def forcingWeightBs09 : List ℕ := [
  forcingWeightB0288, forcingWeightB0289, forcingWeightB0290, forcingWeightB0291,
  forcingWeightB0292, forcingWeightB0293, forcingWeightB0294, forcingWeightB0295,
  forcingWeightB0296, forcingWeightB0297, forcingWeightB0298, forcingWeightB0299,
  forcingWeightB0300, forcingWeightB0301, forcingWeightB0302, forcingWeightB0303,
  forcingWeightB0304, forcingWeightB0305, forcingWeightB0306, forcingWeightB0307,
  forcingWeightB0308, forcingWeightB0309, forcingWeightB0310, forcingWeightB0311,
  forcingWeightB0312, forcingWeightB0313, forcingWeightB0314, forcingWeightB0315,
  forcingWeightB0316, forcingWeightB0317, forcingWeightB0318, forcingWeightB0319]

/-- The rows `288` to `319` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check09 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (288 + r)
      (forcingWeightAs09.getD r 0) (forcingWeightBs09.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0288
  · exact forcingWeight_check0289
  · exact forcingWeight_check0290
  · exact forcingWeight_check0291
  · exact forcingWeight_check0292
  · exact forcingWeight_check0293
  · exact forcingWeight_check0294
  · exact forcingWeight_check0295
  · exact forcingWeight_check0296
  · exact forcingWeight_check0297
  · exact forcingWeight_check0298
  · exact forcingWeight_check0299
  · exact forcingWeight_check0300
  · exact forcingWeight_check0301
  · exact forcingWeight_check0302
  · exact forcingWeight_check0303
  · exact forcingWeight_check0304
  · exact forcingWeight_check0305
  · exact forcingWeight_check0306
  · exact forcingWeight_check0307
  · exact forcingWeight_check0308
  · exact forcingWeight_check0309
  · exact forcingWeight_check0310
  · exact forcingWeight_check0311
  · exact forcingWeight_check0312
  · exact forcingWeight_check0313
  · exact forcingWeight_check0314
  · exact forcingWeight_check0315
  · exact forcingWeight_check0316
  · exact forcingWeight_check0317
  · exact forcingWeight_check0318
  · exact forcingWeight_check0319

end NavierStokes.Nonuniqueness.Exact.November
