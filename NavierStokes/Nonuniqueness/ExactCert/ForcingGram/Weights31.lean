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
# The weights of the rows `992` to `1023` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `992` to `1023`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0992` to `forcingWeightA1023`, `forcingWeightB0992` to
  `forcingWeightB1023`: the stored numerators.
* `forcingWeight_check0992` to `forcingWeight_check1023`: the rows pass the test.
* `forcingWeightAs31`, `forcingWeightBs31`, `forcingWeights_check31`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `992`. Computed during
elaboration. -/
def forcingWeightA0992 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 992)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `992`. Computed during
elaboration. -/
def forcingWeightB0992 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 992)

/-- The stored weights of the row `992` pass the kernel test. -/
theorem forcingWeight_check0992 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 992 forcingWeightA0992
      forcingWeightB0992 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `993`. Computed during
elaboration. -/
def forcingWeightA0993 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 993)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `993`. Computed during
elaboration. -/
def forcingWeightB0993 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 993)

/-- The stored weights of the row `993` pass the kernel test. -/
theorem forcingWeight_check0993 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 993 forcingWeightA0993
      forcingWeightB0993 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `994`. Computed during
elaboration. -/
def forcingWeightA0994 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 994)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `994`. Computed during
elaboration. -/
def forcingWeightB0994 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 994)

/-- The stored weights of the row `994` pass the kernel test. -/
theorem forcingWeight_check0994 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 994 forcingWeightA0994
      forcingWeightB0994 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `995`. Computed during
elaboration. -/
def forcingWeightA0995 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 995)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `995`. Computed during
elaboration. -/
def forcingWeightB0995 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 995)

/-- The stored weights of the row `995` pass the kernel test. -/
theorem forcingWeight_check0995 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 995 forcingWeightA0995
      forcingWeightB0995 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `996`. Computed during
elaboration. -/
def forcingWeightA0996 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 996)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `996`. Computed during
elaboration. -/
def forcingWeightB0996 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 996)

/-- The stored weights of the row `996` pass the kernel test. -/
theorem forcingWeight_check0996 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 996 forcingWeightA0996
      forcingWeightB0996 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `997`. Computed during
elaboration. -/
def forcingWeightA0997 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 997)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `997`. Computed during
elaboration. -/
def forcingWeightB0997 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 997)

/-- The stored weights of the row `997` pass the kernel test. -/
theorem forcingWeight_check0997 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 997 forcingWeightA0997
      forcingWeightB0997 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `998`. Computed during
elaboration. -/
def forcingWeightA0998 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 998)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `998`. Computed during
elaboration. -/
def forcingWeightB0998 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 998)

/-- The stored weights of the row `998` pass the kernel test. -/
theorem forcingWeight_check0998 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 998 forcingWeightA0998
      forcingWeightB0998 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `999`. Computed during
elaboration. -/
def forcingWeightA0999 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 999)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `999`. Computed during
elaboration. -/
def forcingWeightB0999 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 999)

/-- The stored weights of the row `999` pass the kernel test. -/
theorem forcingWeight_check0999 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 999 forcingWeightA0999
      forcingWeightB0999 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1000`. Computed during
elaboration. -/
def forcingWeightA1000 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1000)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1000`. Computed during
elaboration. -/
def forcingWeightB1000 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1000)

/-- The stored weights of the row `1000` pass the kernel test. -/
theorem forcingWeight_check1000 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1000 forcingWeightA1000
      forcingWeightB1000 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1001`. Computed during
elaboration. -/
def forcingWeightA1001 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1001)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1001`. Computed during
elaboration. -/
def forcingWeightB1001 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1001)

/-- The stored weights of the row `1001` pass the kernel test. -/
theorem forcingWeight_check1001 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1001 forcingWeightA1001
      forcingWeightB1001 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1002`. Computed during
elaboration. -/
def forcingWeightA1002 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1002)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1002`. Computed during
elaboration. -/
def forcingWeightB1002 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1002)

/-- The stored weights of the row `1002` pass the kernel test. -/
theorem forcingWeight_check1002 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1002 forcingWeightA1002
      forcingWeightB1002 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1003`. Computed during
elaboration. -/
def forcingWeightA1003 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1003)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1003`. Computed during
elaboration. -/
def forcingWeightB1003 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1003)

/-- The stored weights of the row `1003` pass the kernel test. -/
theorem forcingWeight_check1003 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1003 forcingWeightA1003
      forcingWeightB1003 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1004`. Computed during
elaboration. -/
def forcingWeightA1004 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1004)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1004`. Computed during
elaboration. -/
def forcingWeightB1004 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1004)

/-- The stored weights of the row `1004` pass the kernel test. -/
theorem forcingWeight_check1004 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1004 forcingWeightA1004
      forcingWeightB1004 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1005`. Computed during
elaboration. -/
def forcingWeightA1005 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1005)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1005`. Computed during
elaboration. -/
def forcingWeightB1005 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1005)

/-- The stored weights of the row `1005` pass the kernel test. -/
theorem forcingWeight_check1005 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1005 forcingWeightA1005
      forcingWeightB1005 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1006`. Computed during
elaboration. -/
def forcingWeightA1006 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1006)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1006`. Computed during
elaboration. -/
def forcingWeightB1006 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1006)

/-- The stored weights of the row `1006` pass the kernel test. -/
theorem forcingWeight_check1006 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1006 forcingWeightA1006
      forcingWeightB1006 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1007`. Computed during
elaboration. -/
def forcingWeightA1007 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1007)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1007`. Computed during
elaboration. -/
def forcingWeightB1007 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1007)

/-- The stored weights of the row `1007` pass the kernel test. -/
theorem forcingWeight_check1007 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1007 forcingWeightA1007
      forcingWeightB1007 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1008`. Computed during
elaboration. -/
def forcingWeightA1008 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1008)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1008`. Computed during
elaboration. -/
def forcingWeightB1008 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1008)

/-- The stored weights of the row `1008` pass the kernel test. -/
theorem forcingWeight_check1008 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1008 forcingWeightA1008
      forcingWeightB1008 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1009`. Computed during
elaboration. -/
def forcingWeightA1009 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1009)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1009`. Computed during
elaboration. -/
def forcingWeightB1009 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1009)

/-- The stored weights of the row `1009` pass the kernel test. -/
theorem forcingWeight_check1009 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1009 forcingWeightA1009
      forcingWeightB1009 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1010`. Computed during
elaboration. -/
def forcingWeightA1010 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1010)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1010`. Computed during
elaboration. -/
def forcingWeightB1010 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1010)

/-- The stored weights of the row `1010` pass the kernel test. -/
theorem forcingWeight_check1010 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1010 forcingWeightA1010
      forcingWeightB1010 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1011`. Computed during
elaboration. -/
def forcingWeightA1011 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1011)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1011`. Computed during
elaboration. -/
def forcingWeightB1011 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1011)

/-- The stored weights of the row `1011` pass the kernel test. -/
theorem forcingWeight_check1011 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1011 forcingWeightA1011
      forcingWeightB1011 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1012`. Computed during
elaboration. -/
def forcingWeightA1012 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1012)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1012`. Computed during
elaboration. -/
def forcingWeightB1012 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1012)

/-- The stored weights of the row `1012` pass the kernel test. -/
theorem forcingWeight_check1012 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1012 forcingWeightA1012
      forcingWeightB1012 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1013`. Computed during
elaboration. -/
def forcingWeightA1013 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1013)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1013`. Computed during
elaboration. -/
def forcingWeightB1013 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1013)

/-- The stored weights of the row `1013` pass the kernel test. -/
theorem forcingWeight_check1013 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1013 forcingWeightA1013
      forcingWeightB1013 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1014`. Computed during
elaboration. -/
def forcingWeightA1014 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1014)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1014`. Computed during
elaboration. -/
def forcingWeightB1014 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1014)

/-- The stored weights of the row `1014` pass the kernel test. -/
theorem forcingWeight_check1014 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1014 forcingWeightA1014
      forcingWeightB1014 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1015`. Computed during
elaboration. -/
def forcingWeightA1015 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1015)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1015`. Computed during
elaboration. -/
def forcingWeightB1015 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1015)

/-- The stored weights of the row `1015` pass the kernel test. -/
theorem forcingWeight_check1015 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1015 forcingWeightA1015
      forcingWeightB1015 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1016`. Computed during
elaboration. -/
def forcingWeightA1016 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1016)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1016`. Computed during
elaboration. -/
def forcingWeightB1016 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1016)

/-- The stored weights of the row `1016` pass the kernel test. -/
theorem forcingWeight_check1016 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1016 forcingWeightA1016
      forcingWeightB1016 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1017`. Computed during
elaboration. -/
def forcingWeightA1017 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1017)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1017`. Computed during
elaboration. -/
def forcingWeightB1017 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1017)

/-- The stored weights of the row `1017` pass the kernel test. -/
theorem forcingWeight_check1017 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1017 forcingWeightA1017
      forcingWeightB1017 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1018`. Computed during
elaboration. -/
def forcingWeightA1018 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1018)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1018`. Computed during
elaboration. -/
def forcingWeightB1018 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1018)

/-- The stored weights of the row `1018` pass the kernel test. -/
theorem forcingWeight_check1018 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1018 forcingWeightA1018
      forcingWeightB1018 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1019`. Computed during
elaboration. -/
def forcingWeightA1019 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1019)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1019`. Computed during
elaboration. -/
def forcingWeightB1019 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1019)

/-- The stored weights of the row `1019` pass the kernel test. -/
theorem forcingWeight_check1019 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1019 forcingWeightA1019
      forcingWeightB1019 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1020`. Computed during
elaboration. -/
def forcingWeightA1020 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1020)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1020`. Computed during
elaboration. -/
def forcingWeightB1020 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1020)

/-- The stored weights of the row `1020` pass the kernel test. -/
theorem forcingWeight_check1020 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1020 forcingWeightA1020
      forcingWeightB1020 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1021`. Computed during
elaboration. -/
def forcingWeightA1021 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1021)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1021`. Computed during
elaboration. -/
def forcingWeightB1021 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1021)

/-- The stored weights of the row `1021` pass the kernel test. -/
theorem forcingWeight_check1021 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1021 forcingWeightA1021
      forcingWeightB1021 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1022`. Computed during
elaboration. -/
def forcingWeightA1022 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1022)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1022`. Computed during
elaboration. -/
def forcingWeightB1022 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1022)

/-- The stored weights of the row `1022` pass the kernel test. -/
theorem forcingWeight_check1022 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1022 forcingWeightA1022
      forcingWeightB1022 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `1023`. Computed during
elaboration. -/
def forcingWeightA1023 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 1023)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `1023`. Computed during
elaboration. -/
def forcingWeightB1023 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 1023)

/-- The stored weights of the row `1023` pass the kernel test. -/
theorem forcingWeight_check1023 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 1023 forcingWeightA1023
      forcingWeightB1023 = true := by
  cega

/-- The stored numerators `a` of the rows `992` to `1023`. -/
def forcingWeightAs31 : List ℕ := [
  forcingWeightA0992, forcingWeightA0993, forcingWeightA0994, forcingWeightA0995,
  forcingWeightA0996, forcingWeightA0997, forcingWeightA0998, forcingWeightA0999,
  forcingWeightA1000, forcingWeightA1001, forcingWeightA1002, forcingWeightA1003,
  forcingWeightA1004, forcingWeightA1005, forcingWeightA1006, forcingWeightA1007,
  forcingWeightA1008, forcingWeightA1009, forcingWeightA1010, forcingWeightA1011,
  forcingWeightA1012, forcingWeightA1013, forcingWeightA1014, forcingWeightA1015,
  forcingWeightA1016, forcingWeightA1017, forcingWeightA1018, forcingWeightA1019,
  forcingWeightA1020, forcingWeightA1021, forcingWeightA1022, forcingWeightA1023]

/-- The stored numerators `b` of the rows `992` to `1023`. -/
def forcingWeightBs31 : List ℕ := [
  forcingWeightB0992, forcingWeightB0993, forcingWeightB0994, forcingWeightB0995,
  forcingWeightB0996, forcingWeightB0997, forcingWeightB0998, forcingWeightB0999,
  forcingWeightB1000, forcingWeightB1001, forcingWeightB1002, forcingWeightB1003,
  forcingWeightB1004, forcingWeightB1005, forcingWeightB1006, forcingWeightB1007,
  forcingWeightB1008, forcingWeightB1009, forcingWeightB1010, forcingWeightB1011,
  forcingWeightB1012, forcingWeightB1013, forcingWeightB1014, forcingWeightB1015,
  forcingWeightB1016, forcingWeightB1017, forcingWeightB1018, forcingWeightB1019,
  forcingWeightB1020, forcingWeightB1021, forcingWeightB1022, forcingWeightB1023]

/-- The rows `992` to `1023` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check31 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (992 + r)
      (forcingWeightAs31.getD r 0) (forcingWeightBs31.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0992
  · exact forcingWeight_check0993
  · exact forcingWeight_check0994
  · exact forcingWeight_check0995
  · exact forcingWeight_check0996
  · exact forcingWeight_check0997
  · exact forcingWeight_check0998
  · exact forcingWeight_check0999
  · exact forcingWeight_check1000
  · exact forcingWeight_check1001
  · exact forcingWeight_check1002
  · exact forcingWeight_check1003
  · exact forcingWeight_check1004
  · exact forcingWeight_check1005
  · exact forcingWeight_check1006
  · exact forcingWeight_check1007
  · exact forcingWeight_check1008
  · exact forcingWeight_check1009
  · exact forcingWeight_check1010
  · exact forcingWeight_check1011
  · exact forcingWeight_check1012
  · exact forcingWeight_check1013
  · exact forcingWeight_check1014
  · exact forcingWeight_check1015
  · exact forcingWeight_check1016
  · exact forcingWeight_check1017
  · exact forcingWeight_check1018
  · exact forcingWeight_check1019
  · exact forcingWeight_check1020
  · exact forcingWeight_check1021
  · exact forcingWeight_check1022
  · exact forcingWeight_check1023

end NavierStokes.Nonuniqueness.Exact.November
