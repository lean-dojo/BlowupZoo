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
# The weights of the rows `32` to `63` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `32` to `63`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0032` to `forcingWeightA0063`, `forcingWeightB0032` to
  `forcingWeightB0063`: the stored numerators.
* `forcingWeight_check0032` to `forcingWeight_check0063`: the rows pass the test.
* `forcingWeightAs01`, `forcingWeightBs01`, `forcingWeights_check01`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `32`. Computed during
elaboration. -/
def forcingWeightA0032 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 32)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `32`. Computed during
elaboration. -/
def forcingWeightB0032 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 32)

/-- The stored weights of the row `32` pass the kernel test. -/
theorem forcingWeight_check0032 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 32 forcingWeightA0032
      forcingWeightB0032 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `33`. Computed during
elaboration. -/
def forcingWeightA0033 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 33)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `33`. Computed during
elaboration. -/
def forcingWeightB0033 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 33)

/-- The stored weights of the row `33` pass the kernel test. -/
theorem forcingWeight_check0033 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 33 forcingWeightA0033
      forcingWeightB0033 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `34`. Computed during
elaboration. -/
def forcingWeightA0034 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 34)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `34`. Computed during
elaboration. -/
def forcingWeightB0034 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 34)

/-- The stored weights of the row `34` pass the kernel test. -/
theorem forcingWeight_check0034 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 34 forcingWeightA0034
      forcingWeightB0034 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `35`. Computed during
elaboration. -/
def forcingWeightA0035 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 35)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `35`. Computed during
elaboration. -/
def forcingWeightB0035 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 35)

/-- The stored weights of the row `35` pass the kernel test. -/
theorem forcingWeight_check0035 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 35 forcingWeightA0035
      forcingWeightB0035 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `36`. Computed during
elaboration. -/
def forcingWeightA0036 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 36)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `36`. Computed during
elaboration. -/
def forcingWeightB0036 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 36)

/-- The stored weights of the row `36` pass the kernel test. -/
theorem forcingWeight_check0036 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 36 forcingWeightA0036
      forcingWeightB0036 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `37`. Computed during
elaboration. -/
def forcingWeightA0037 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 37)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `37`. Computed during
elaboration. -/
def forcingWeightB0037 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 37)

/-- The stored weights of the row `37` pass the kernel test. -/
theorem forcingWeight_check0037 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 37 forcingWeightA0037
      forcingWeightB0037 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `38`. Computed during
elaboration. -/
def forcingWeightA0038 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 38)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `38`. Computed during
elaboration. -/
def forcingWeightB0038 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 38)

/-- The stored weights of the row `38` pass the kernel test. -/
theorem forcingWeight_check0038 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 38 forcingWeightA0038
      forcingWeightB0038 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `39`. Computed during
elaboration. -/
def forcingWeightA0039 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 39)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `39`. Computed during
elaboration. -/
def forcingWeightB0039 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 39)

/-- The stored weights of the row `39` pass the kernel test. -/
theorem forcingWeight_check0039 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 39 forcingWeightA0039
      forcingWeightB0039 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `40`. Computed during
elaboration. -/
def forcingWeightA0040 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 40)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `40`. Computed during
elaboration. -/
def forcingWeightB0040 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 40)

/-- The stored weights of the row `40` pass the kernel test. -/
theorem forcingWeight_check0040 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 40 forcingWeightA0040
      forcingWeightB0040 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `41`. Computed during
elaboration. -/
def forcingWeightA0041 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 41)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `41`. Computed during
elaboration. -/
def forcingWeightB0041 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 41)

/-- The stored weights of the row `41` pass the kernel test. -/
theorem forcingWeight_check0041 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 41 forcingWeightA0041
      forcingWeightB0041 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `42`. Computed during
elaboration. -/
def forcingWeightA0042 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 42)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `42`. Computed during
elaboration. -/
def forcingWeightB0042 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 42)

/-- The stored weights of the row `42` pass the kernel test. -/
theorem forcingWeight_check0042 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 42 forcingWeightA0042
      forcingWeightB0042 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `43`. Computed during
elaboration. -/
def forcingWeightA0043 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 43)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `43`. Computed during
elaboration. -/
def forcingWeightB0043 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 43)

/-- The stored weights of the row `43` pass the kernel test. -/
theorem forcingWeight_check0043 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 43 forcingWeightA0043
      forcingWeightB0043 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `44`. Computed during
elaboration. -/
def forcingWeightA0044 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 44)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `44`. Computed during
elaboration. -/
def forcingWeightB0044 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 44)

/-- The stored weights of the row `44` pass the kernel test. -/
theorem forcingWeight_check0044 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 44 forcingWeightA0044
      forcingWeightB0044 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `45`. Computed during
elaboration. -/
def forcingWeightA0045 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 45)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `45`. Computed during
elaboration. -/
def forcingWeightB0045 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 45)

/-- The stored weights of the row `45` pass the kernel test. -/
theorem forcingWeight_check0045 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 45 forcingWeightA0045
      forcingWeightB0045 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `46`. Computed during
elaboration. -/
def forcingWeightA0046 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 46)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `46`. Computed during
elaboration. -/
def forcingWeightB0046 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 46)

/-- The stored weights of the row `46` pass the kernel test. -/
theorem forcingWeight_check0046 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 46 forcingWeightA0046
      forcingWeightB0046 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `47`. Computed during
elaboration. -/
def forcingWeightA0047 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 47)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `47`. Computed during
elaboration. -/
def forcingWeightB0047 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 47)

/-- The stored weights of the row `47` pass the kernel test. -/
theorem forcingWeight_check0047 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 47 forcingWeightA0047
      forcingWeightB0047 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `48`. Computed during
elaboration. -/
def forcingWeightA0048 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 48)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `48`. Computed during
elaboration. -/
def forcingWeightB0048 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 48)

/-- The stored weights of the row `48` pass the kernel test. -/
theorem forcingWeight_check0048 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 48 forcingWeightA0048
      forcingWeightB0048 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `49`. Computed during
elaboration. -/
def forcingWeightA0049 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 49)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `49`. Computed during
elaboration. -/
def forcingWeightB0049 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 49)

/-- The stored weights of the row `49` pass the kernel test. -/
theorem forcingWeight_check0049 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 49 forcingWeightA0049
      forcingWeightB0049 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `50`. Computed during
elaboration. -/
def forcingWeightA0050 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 50)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `50`. Computed during
elaboration. -/
def forcingWeightB0050 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 50)

/-- The stored weights of the row `50` pass the kernel test. -/
theorem forcingWeight_check0050 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 50 forcingWeightA0050
      forcingWeightB0050 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `51`. Computed during
elaboration. -/
def forcingWeightA0051 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 51)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `51`. Computed during
elaboration. -/
def forcingWeightB0051 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 51)

/-- The stored weights of the row `51` pass the kernel test. -/
theorem forcingWeight_check0051 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 51 forcingWeightA0051
      forcingWeightB0051 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `52`. Computed during
elaboration. -/
def forcingWeightA0052 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 52)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `52`. Computed during
elaboration. -/
def forcingWeightB0052 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 52)

/-- The stored weights of the row `52` pass the kernel test. -/
theorem forcingWeight_check0052 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 52 forcingWeightA0052
      forcingWeightB0052 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `53`. Computed during
elaboration. -/
def forcingWeightA0053 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 53)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `53`. Computed during
elaboration. -/
def forcingWeightB0053 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 53)

/-- The stored weights of the row `53` pass the kernel test. -/
theorem forcingWeight_check0053 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 53 forcingWeightA0053
      forcingWeightB0053 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `54`. Computed during
elaboration. -/
def forcingWeightA0054 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 54)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `54`. Computed during
elaboration. -/
def forcingWeightB0054 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 54)

/-- The stored weights of the row `54` pass the kernel test. -/
theorem forcingWeight_check0054 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 54 forcingWeightA0054
      forcingWeightB0054 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `55`. Computed during
elaboration. -/
def forcingWeightA0055 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 55)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `55`. Computed during
elaboration. -/
def forcingWeightB0055 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 55)

/-- The stored weights of the row `55` pass the kernel test. -/
theorem forcingWeight_check0055 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 55 forcingWeightA0055
      forcingWeightB0055 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `56`. Computed during
elaboration. -/
def forcingWeightA0056 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 56)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `56`. Computed during
elaboration. -/
def forcingWeightB0056 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 56)

/-- The stored weights of the row `56` pass the kernel test. -/
theorem forcingWeight_check0056 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 56 forcingWeightA0056
      forcingWeightB0056 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `57`. Computed during
elaboration. -/
def forcingWeightA0057 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 57)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `57`. Computed during
elaboration. -/
def forcingWeightB0057 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 57)

/-- The stored weights of the row `57` pass the kernel test. -/
theorem forcingWeight_check0057 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 57 forcingWeightA0057
      forcingWeightB0057 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `58`. Computed during
elaboration. -/
def forcingWeightA0058 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 58)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `58`. Computed during
elaboration. -/
def forcingWeightB0058 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 58)

/-- The stored weights of the row `58` pass the kernel test. -/
theorem forcingWeight_check0058 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 58 forcingWeightA0058
      forcingWeightB0058 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `59`. Computed during
elaboration. -/
def forcingWeightA0059 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 59)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `59`. Computed during
elaboration. -/
def forcingWeightB0059 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 59)

/-- The stored weights of the row `59` pass the kernel test. -/
theorem forcingWeight_check0059 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 59 forcingWeightA0059
      forcingWeightB0059 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `60`. Computed during
elaboration. -/
def forcingWeightA0060 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 60)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `60`. Computed during
elaboration. -/
def forcingWeightB0060 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 60)

/-- The stored weights of the row `60` pass the kernel test. -/
theorem forcingWeight_check0060 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 60 forcingWeightA0060
      forcingWeightB0060 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `61`. Computed during
elaboration. -/
def forcingWeightA0061 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 61)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `61`. Computed during
elaboration. -/
def forcingWeightB0061 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 61)

/-- The stored weights of the row `61` pass the kernel test. -/
theorem forcingWeight_check0061 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 61 forcingWeightA0061
      forcingWeightB0061 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `62`. Computed during
elaboration. -/
def forcingWeightA0062 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 62)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `62`. Computed during
elaboration. -/
def forcingWeightB0062 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 62)

/-- The stored weights of the row `62` pass the kernel test. -/
theorem forcingWeight_check0062 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 62 forcingWeightA0062
      forcingWeightB0062 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `63`. Computed during
elaboration. -/
def forcingWeightA0063 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 63)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `63`. Computed during
elaboration. -/
def forcingWeightB0063 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 63)

/-- The stored weights of the row `63` pass the kernel test. -/
theorem forcingWeight_check0063 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 63 forcingWeightA0063
      forcingWeightB0063 = true := by
  cega

/-- The stored numerators `a` of the rows `32` to `63`. -/
def forcingWeightAs01 : List ℕ := [
  forcingWeightA0032, forcingWeightA0033, forcingWeightA0034, forcingWeightA0035,
  forcingWeightA0036, forcingWeightA0037, forcingWeightA0038, forcingWeightA0039,
  forcingWeightA0040, forcingWeightA0041, forcingWeightA0042, forcingWeightA0043,
  forcingWeightA0044, forcingWeightA0045, forcingWeightA0046, forcingWeightA0047,
  forcingWeightA0048, forcingWeightA0049, forcingWeightA0050, forcingWeightA0051,
  forcingWeightA0052, forcingWeightA0053, forcingWeightA0054, forcingWeightA0055,
  forcingWeightA0056, forcingWeightA0057, forcingWeightA0058, forcingWeightA0059,
  forcingWeightA0060, forcingWeightA0061, forcingWeightA0062, forcingWeightA0063]

/-- The stored numerators `b` of the rows `32` to `63`. -/
def forcingWeightBs01 : List ℕ := [
  forcingWeightB0032, forcingWeightB0033, forcingWeightB0034, forcingWeightB0035,
  forcingWeightB0036, forcingWeightB0037, forcingWeightB0038, forcingWeightB0039,
  forcingWeightB0040, forcingWeightB0041, forcingWeightB0042, forcingWeightB0043,
  forcingWeightB0044, forcingWeightB0045, forcingWeightB0046, forcingWeightB0047,
  forcingWeightB0048, forcingWeightB0049, forcingWeightB0050, forcingWeightB0051,
  forcingWeightB0052, forcingWeightB0053, forcingWeightB0054, forcingWeightB0055,
  forcingWeightB0056, forcingWeightB0057, forcingWeightB0058, forcingWeightB0059,
  forcingWeightB0060, forcingWeightB0061, forcingWeightB0062, forcingWeightB0063]

/-- The rows `32` to `63` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check01 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (32 + r)
      (forcingWeightAs01.getD r 0) (forcingWeightBs01.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0032
  · exact forcingWeight_check0033
  · exact forcingWeight_check0034
  · exact forcingWeight_check0035
  · exact forcingWeight_check0036
  · exact forcingWeight_check0037
  · exact forcingWeight_check0038
  · exact forcingWeight_check0039
  · exact forcingWeight_check0040
  · exact forcingWeight_check0041
  · exact forcingWeight_check0042
  · exact forcingWeight_check0043
  · exact forcingWeight_check0044
  · exact forcingWeight_check0045
  · exact forcingWeight_check0046
  · exact forcingWeight_check0047
  · exact forcingWeight_check0048
  · exact forcingWeight_check0049
  · exact forcingWeight_check0050
  · exact forcingWeight_check0051
  · exact forcingWeight_check0052
  · exact forcingWeight_check0053
  · exact forcingWeight_check0054
  · exact forcingWeight_check0055
  · exact forcingWeight_check0056
  · exact forcingWeight_check0057
  · exact forcingWeight_check0058
  · exact forcingWeight_check0059
  · exact forcingWeight_check0060
  · exact forcingWeight_check0061
  · exact forcingWeight_check0062
  · exact forcingWeight_check0063

end NavierStokes.Nonuniqueness.Exact.November
