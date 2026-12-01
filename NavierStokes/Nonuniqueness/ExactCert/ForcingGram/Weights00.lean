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
# The weights of the rows `0` to `31` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `0` to `31`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0000` to `forcingWeightA0031`, `forcingWeightB0000` to
  `forcingWeightB0031`: the stored numerators.
* `forcingWeight_check0000` to `forcingWeight_check0031`: the rows pass the test.
* `forcingWeightAs00`, `forcingWeightBs00`, `forcingWeights_check00`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `0`. Computed during
elaboration. -/
def forcingWeightA0000 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 0)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `0`. Computed during
elaboration. -/
def forcingWeightB0000 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 0)

/-- The stored weights of the row `0` pass the kernel test. -/
theorem forcingWeight_check0000 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 0 forcingWeightA0000
      forcingWeightB0000 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1`. Computed during
elaboration. -/
def forcingWeightA0001 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1`. Computed during
elaboration. -/
def forcingWeightB0001 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1)

/-- The stored weights of the row `1` pass the kernel test. -/
theorem forcingWeight_check0001 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1 forcingWeightA0001
      forcingWeightB0001 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `2`. Computed during
elaboration. -/
def forcingWeightA0002 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 2)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `2`. Computed during
elaboration. -/
def forcingWeightB0002 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 2)

/-- The stored weights of the row `2` pass the kernel test. -/
theorem forcingWeight_check0002 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 2 forcingWeightA0002
      forcingWeightB0002 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `3`. Computed during
elaboration. -/
def forcingWeightA0003 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 3)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `3`. Computed during
elaboration. -/
def forcingWeightB0003 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 3)

/-- The stored weights of the row `3` pass the kernel test. -/
theorem forcingWeight_check0003 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 3 forcingWeightA0003
      forcingWeightB0003 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `4`. Computed during
elaboration. -/
def forcingWeightA0004 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 4)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `4`. Computed during
elaboration. -/
def forcingWeightB0004 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 4)

/-- The stored weights of the row `4` pass the kernel test. -/
theorem forcingWeight_check0004 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 4 forcingWeightA0004
      forcingWeightB0004 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `5`. Computed during
elaboration. -/
def forcingWeightA0005 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 5)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `5`. Computed during
elaboration. -/
def forcingWeightB0005 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 5)

/-- The stored weights of the row `5` pass the kernel test. -/
theorem forcingWeight_check0005 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 5 forcingWeightA0005
      forcingWeightB0005 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `6`. Computed during
elaboration. -/
def forcingWeightA0006 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 6)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `6`. Computed during
elaboration. -/
def forcingWeightB0006 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 6)

/-- The stored weights of the row `6` pass the kernel test. -/
theorem forcingWeight_check0006 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 6 forcingWeightA0006
      forcingWeightB0006 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `7`. Computed during
elaboration. -/
def forcingWeightA0007 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 7)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `7`. Computed during
elaboration. -/
def forcingWeightB0007 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 7)

/-- The stored weights of the row `7` pass the kernel test. -/
theorem forcingWeight_check0007 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 7 forcingWeightA0007
      forcingWeightB0007 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `8`. Computed during
elaboration. -/
def forcingWeightA0008 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 8)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `8`. Computed during
elaboration. -/
def forcingWeightB0008 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 8)

/-- The stored weights of the row `8` pass the kernel test. -/
theorem forcingWeight_check0008 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 8 forcingWeightA0008
      forcingWeightB0008 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `9`. Computed during
elaboration. -/
def forcingWeightA0009 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 9)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `9`. Computed during
elaboration. -/
def forcingWeightB0009 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 9)

/-- The stored weights of the row `9` pass the kernel test. -/
theorem forcingWeight_check0009 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 9 forcingWeightA0009
      forcingWeightB0009 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `10`. Computed during
elaboration. -/
def forcingWeightA0010 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 10)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `10`. Computed during
elaboration. -/
def forcingWeightB0010 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 10)

/-- The stored weights of the row `10` pass the kernel test. -/
theorem forcingWeight_check0010 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 10 forcingWeightA0010
      forcingWeightB0010 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `11`. Computed during
elaboration. -/
def forcingWeightA0011 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 11)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `11`. Computed during
elaboration. -/
def forcingWeightB0011 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 11)

/-- The stored weights of the row `11` pass the kernel test. -/
theorem forcingWeight_check0011 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 11 forcingWeightA0011
      forcingWeightB0011 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `12`. Computed during
elaboration. -/
def forcingWeightA0012 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 12)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `12`. Computed during
elaboration. -/
def forcingWeightB0012 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 12)

/-- The stored weights of the row `12` pass the kernel test. -/
theorem forcingWeight_check0012 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 12 forcingWeightA0012
      forcingWeightB0012 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `13`. Computed during
elaboration. -/
def forcingWeightA0013 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 13)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `13`. Computed during
elaboration. -/
def forcingWeightB0013 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 13)

/-- The stored weights of the row `13` pass the kernel test. -/
theorem forcingWeight_check0013 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 13 forcingWeightA0013
      forcingWeightB0013 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `14`. Computed during
elaboration. -/
def forcingWeightA0014 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 14)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `14`. Computed during
elaboration. -/
def forcingWeightB0014 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 14)

/-- The stored weights of the row `14` pass the kernel test. -/
theorem forcingWeight_check0014 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 14 forcingWeightA0014
      forcingWeightB0014 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `15`. Computed during
elaboration. -/
def forcingWeightA0015 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 15)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `15`. Computed during
elaboration. -/
def forcingWeightB0015 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 15)

/-- The stored weights of the row `15` pass the kernel test. -/
theorem forcingWeight_check0015 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 15 forcingWeightA0015
      forcingWeightB0015 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `16`. Computed during
elaboration. -/
def forcingWeightA0016 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 16)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `16`. Computed during
elaboration. -/
def forcingWeightB0016 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 16)

/-- The stored weights of the row `16` pass the kernel test. -/
theorem forcingWeight_check0016 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 16 forcingWeightA0016
      forcingWeightB0016 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `17`. Computed during
elaboration. -/
def forcingWeightA0017 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 17)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `17`. Computed during
elaboration. -/
def forcingWeightB0017 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 17)

/-- The stored weights of the row `17` pass the kernel test. -/
theorem forcingWeight_check0017 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 17 forcingWeightA0017
      forcingWeightB0017 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `18`. Computed during
elaboration. -/
def forcingWeightA0018 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 18)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `18`. Computed during
elaboration. -/
def forcingWeightB0018 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 18)

/-- The stored weights of the row `18` pass the kernel test. -/
theorem forcingWeight_check0018 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 18 forcingWeightA0018
      forcingWeightB0018 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `19`. Computed during
elaboration. -/
def forcingWeightA0019 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 19)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `19`. Computed during
elaboration. -/
def forcingWeightB0019 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 19)

/-- The stored weights of the row `19` pass the kernel test. -/
theorem forcingWeight_check0019 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 19 forcingWeightA0019
      forcingWeightB0019 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `20`. Computed during
elaboration. -/
def forcingWeightA0020 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 20)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `20`. Computed during
elaboration. -/
def forcingWeightB0020 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 20)

/-- The stored weights of the row `20` pass the kernel test. -/
theorem forcingWeight_check0020 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 20 forcingWeightA0020
      forcingWeightB0020 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `21`. Computed during
elaboration. -/
def forcingWeightA0021 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 21)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `21`. Computed during
elaboration. -/
def forcingWeightB0021 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 21)

/-- The stored weights of the row `21` pass the kernel test. -/
theorem forcingWeight_check0021 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 21 forcingWeightA0021
      forcingWeightB0021 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `22`. Computed during
elaboration. -/
def forcingWeightA0022 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 22)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `22`. Computed during
elaboration. -/
def forcingWeightB0022 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 22)

/-- The stored weights of the row `22` pass the kernel test. -/
theorem forcingWeight_check0022 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 22 forcingWeightA0022
      forcingWeightB0022 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `23`. Computed during
elaboration. -/
def forcingWeightA0023 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 23)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `23`. Computed during
elaboration. -/
def forcingWeightB0023 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 23)

/-- The stored weights of the row `23` pass the kernel test. -/
theorem forcingWeight_check0023 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 23 forcingWeightA0023
      forcingWeightB0023 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `24`. Computed during
elaboration. -/
def forcingWeightA0024 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 24)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `24`. Computed during
elaboration. -/
def forcingWeightB0024 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 24)

/-- The stored weights of the row `24` pass the kernel test. -/
theorem forcingWeight_check0024 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 24 forcingWeightA0024
      forcingWeightB0024 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `25`. Computed during
elaboration. -/
def forcingWeightA0025 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 25)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `25`. Computed during
elaboration. -/
def forcingWeightB0025 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 25)

/-- The stored weights of the row `25` pass the kernel test. -/
theorem forcingWeight_check0025 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 25 forcingWeightA0025
      forcingWeightB0025 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `26`. Computed during
elaboration. -/
def forcingWeightA0026 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 26)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `26`. Computed during
elaboration. -/
def forcingWeightB0026 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 26)

/-- The stored weights of the row `26` pass the kernel test. -/
theorem forcingWeight_check0026 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 26 forcingWeightA0026
      forcingWeightB0026 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `27`. Computed during
elaboration. -/
def forcingWeightA0027 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 27)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `27`. Computed during
elaboration. -/
def forcingWeightB0027 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 27)

/-- The stored weights of the row `27` pass the kernel test. -/
theorem forcingWeight_check0027 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 27 forcingWeightA0027
      forcingWeightB0027 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `28`. Computed during
elaboration. -/
def forcingWeightA0028 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 28)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `28`. Computed during
elaboration. -/
def forcingWeightB0028 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 28)

/-- The stored weights of the row `28` pass the kernel test. -/
theorem forcingWeight_check0028 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 28 forcingWeightA0028
      forcingWeightB0028 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `29`. Computed during
elaboration. -/
def forcingWeightA0029 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 29)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `29`. Computed during
elaboration. -/
def forcingWeightB0029 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 29)

/-- The stored weights of the row `29` pass the kernel test. -/
theorem forcingWeight_check0029 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 29 forcingWeightA0029
      forcingWeightB0029 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `30`. Computed during
elaboration. -/
def forcingWeightA0030 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 30)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `30`. Computed during
elaboration. -/
def forcingWeightB0030 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 30)

/-- The stored weights of the row `30` pass the kernel test. -/
theorem forcingWeight_check0030 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 30 forcingWeightA0030
      forcingWeightB0030 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `31`. Computed during
elaboration. -/
def forcingWeightA0031 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 31)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `31`. Computed during
elaboration. -/
def forcingWeightB0031 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 31)

/-- The stored weights of the row `31` pass the kernel test. -/
theorem forcingWeight_check0031 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 31 forcingWeightA0031
      forcingWeightB0031 = true := by
  cega

/-- The stored numerators `a` of the rows `0` to `31`. -/
def forcingWeightAs00 : List ℕ := [
  forcingWeightA0000, forcingWeightA0001, forcingWeightA0002, forcingWeightA0003,
  forcingWeightA0004, forcingWeightA0005, forcingWeightA0006, forcingWeightA0007,
  forcingWeightA0008, forcingWeightA0009, forcingWeightA0010, forcingWeightA0011,
  forcingWeightA0012, forcingWeightA0013, forcingWeightA0014, forcingWeightA0015,
  forcingWeightA0016, forcingWeightA0017, forcingWeightA0018, forcingWeightA0019,
  forcingWeightA0020, forcingWeightA0021, forcingWeightA0022, forcingWeightA0023,
  forcingWeightA0024, forcingWeightA0025, forcingWeightA0026, forcingWeightA0027,
  forcingWeightA0028, forcingWeightA0029, forcingWeightA0030, forcingWeightA0031]

/-- The stored numerators `b` of the rows `0` to `31`. -/
def forcingWeightBs00 : List ℕ := [
  forcingWeightB0000, forcingWeightB0001, forcingWeightB0002, forcingWeightB0003,
  forcingWeightB0004, forcingWeightB0005, forcingWeightB0006, forcingWeightB0007,
  forcingWeightB0008, forcingWeightB0009, forcingWeightB0010, forcingWeightB0011,
  forcingWeightB0012, forcingWeightB0013, forcingWeightB0014, forcingWeightB0015,
  forcingWeightB0016, forcingWeightB0017, forcingWeightB0018, forcingWeightB0019,
  forcingWeightB0020, forcingWeightB0021, forcingWeightB0022, forcingWeightB0023,
  forcingWeightB0024, forcingWeightB0025, forcingWeightB0026, forcingWeightB0027,
  forcingWeightB0028, forcingWeightB0029, forcingWeightB0030, forcingWeightB0031]

/-- The rows `0` to `31` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check00 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (0 + r)
      (forcingWeightAs00.getD r 0) (forcingWeightBs00.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0000
  · exact forcingWeight_check0001
  · exact forcingWeight_check0002
  · exact forcingWeight_check0003
  · exact forcingWeight_check0004
  · exact forcingWeight_check0005
  · exact forcingWeight_check0006
  · exact forcingWeight_check0007
  · exact forcingWeight_check0008
  · exact forcingWeight_check0009
  · exact forcingWeight_check0010
  · exact forcingWeight_check0011
  · exact forcingWeight_check0012
  · exact forcingWeight_check0013
  · exact forcingWeight_check0014
  · exact forcingWeight_check0015
  · exact forcingWeight_check0016
  · exact forcingWeight_check0017
  · exact forcingWeight_check0018
  · exact forcingWeight_check0019
  · exact forcingWeight_check0020
  · exact forcingWeight_check0021
  · exact forcingWeight_check0022
  · exact forcingWeight_check0023
  · exact forcingWeight_check0024
  · exact forcingWeight_check0025
  · exact forcingWeight_check0026
  · exact forcingWeight_check0027
  · exact forcingWeight_check0028
  · exact forcingWeight_check0029
  · exact forcingWeight_check0030
  · exact forcingWeight_check0031

end NavierStokes.Nonuniqueness.Exact.November
