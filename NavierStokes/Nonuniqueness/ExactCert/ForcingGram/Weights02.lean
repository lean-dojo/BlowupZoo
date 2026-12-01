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
# The weights of the rows `64` to `95` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `64` to `95`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0064` to `forcingWeightA0095`, `forcingWeightB0064` to
  `forcingWeightB0095`: the stored numerators.
* `forcingWeight_check0064` to `forcingWeight_check0095`: the rows pass the test.
* `forcingWeightAs02`, `forcingWeightBs02`, `forcingWeights_check02`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `64`. Computed during
elaboration. -/
def forcingWeightA0064 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 64)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `64`. Computed during
elaboration. -/
def forcingWeightB0064 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 64)

/-- The stored weights of the row `64` pass the kernel test. -/
theorem forcingWeight_check0064 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 64 forcingWeightA0064
      forcingWeightB0064 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `65`. Computed during
elaboration. -/
def forcingWeightA0065 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 65)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `65`. Computed during
elaboration. -/
def forcingWeightB0065 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 65)

/-- The stored weights of the row `65` pass the kernel test. -/
theorem forcingWeight_check0065 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 65 forcingWeightA0065
      forcingWeightB0065 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `66`. Computed during
elaboration. -/
def forcingWeightA0066 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 66)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `66`. Computed during
elaboration. -/
def forcingWeightB0066 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 66)

/-- The stored weights of the row `66` pass the kernel test. -/
theorem forcingWeight_check0066 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 66 forcingWeightA0066
      forcingWeightB0066 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `67`. Computed during
elaboration. -/
def forcingWeightA0067 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 67)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `67`. Computed during
elaboration. -/
def forcingWeightB0067 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 67)

/-- The stored weights of the row `67` pass the kernel test. -/
theorem forcingWeight_check0067 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 67 forcingWeightA0067
      forcingWeightB0067 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `68`. Computed during
elaboration. -/
def forcingWeightA0068 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 68)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `68`. Computed during
elaboration. -/
def forcingWeightB0068 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 68)

/-- The stored weights of the row `68` pass the kernel test. -/
theorem forcingWeight_check0068 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 68 forcingWeightA0068
      forcingWeightB0068 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `69`. Computed during
elaboration. -/
def forcingWeightA0069 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 69)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `69`. Computed during
elaboration. -/
def forcingWeightB0069 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 69)

/-- The stored weights of the row `69` pass the kernel test. -/
theorem forcingWeight_check0069 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 69 forcingWeightA0069
      forcingWeightB0069 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `70`. Computed during
elaboration. -/
def forcingWeightA0070 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 70)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `70`. Computed during
elaboration. -/
def forcingWeightB0070 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 70)

/-- The stored weights of the row `70` pass the kernel test. -/
theorem forcingWeight_check0070 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 70 forcingWeightA0070
      forcingWeightB0070 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `71`. Computed during
elaboration. -/
def forcingWeightA0071 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 71)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `71`. Computed during
elaboration. -/
def forcingWeightB0071 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 71)

/-- The stored weights of the row `71` pass the kernel test. -/
theorem forcingWeight_check0071 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 71 forcingWeightA0071
      forcingWeightB0071 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `72`. Computed during
elaboration. -/
def forcingWeightA0072 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 72)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `72`. Computed during
elaboration. -/
def forcingWeightB0072 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 72)

/-- The stored weights of the row `72` pass the kernel test. -/
theorem forcingWeight_check0072 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 72 forcingWeightA0072
      forcingWeightB0072 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `73`. Computed during
elaboration. -/
def forcingWeightA0073 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 73)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `73`. Computed during
elaboration. -/
def forcingWeightB0073 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 73)

/-- The stored weights of the row `73` pass the kernel test. -/
theorem forcingWeight_check0073 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 73 forcingWeightA0073
      forcingWeightB0073 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `74`. Computed during
elaboration. -/
def forcingWeightA0074 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 74)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `74`. Computed during
elaboration. -/
def forcingWeightB0074 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 74)

/-- The stored weights of the row `74` pass the kernel test. -/
theorem forcingWeight_check0074 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 74 forcingWeightA0074
      forcingWeightB0074 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `75`. Computed during
elaboration. -/
def forcingWeightA0075 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 75)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `75`. Computed during
elaboration. -/
def forcingWeightB0075 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 75)

/-- The stored weights of the row `75` pass the kernel test. -/
theorem forcingWeight_check0075 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 75 forcingWeightA0075
      forcingWeightB0075 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `76`. Computed during
elaboration. -/
def forcingWeightA0076 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 76)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `76`. Computed during
elaboration. -/
def forcingWeightB0076 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 76)

/-- The stored weights of the row `76` pass the kernel test. -/
theorem forcingWeight_check0076 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 76 forcingWeightA0076
      forcingWeightB0076 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `77`. Computed during
elaboration. -/
def forcingWeightA0077 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 77)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `77`. Computed during
elaboration. -/
def forcingWeightB0077 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 77)

/-- The stored weights of the row `77` pass the kernel test. -/
theorem forcingWeight_check0077 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 77 forcingWeightA0077
      forcingWeightB0077 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `78`. Computed during
elaboration. -/
def forcingWeightA0078 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 78)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `78`. Computed during
elaboration. -/
def forcingWeightB0078 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 78)

/-- The stored weights of the row `78` pass the kernel test. -/
theorem forcingWeight_check0078 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 78 forcingWeightA0078
      forcingWeightB0078 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `79`. Computed during
elaboration. -/
def forcingWeightA0079 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 79)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `79`. Computed during
elaboration. -/
def forcingWeightB0079 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 79)

/-- The stored weights of the row `79` pass the kernel test. -/
theorem forcingWeight_check0079 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 79 forcingWeightA0079
      forcingWeightB0079 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `80`. Computed during
elaboration. -/
def forcingWeightA0080 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 80)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `80`. Computed during
elaboration. -/
def forcingWeightB0080 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 80)

/-- The stored weights of the row `80` pass the kernel test. -/
theorem forcingWeight_check0080 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 80 forcingWeightA0080
      forcingWeightB0080 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `81`. Computed during
elaboration. -/
def forcingWeightA0081 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 81)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `81`. Computed during
elaboration. -/
def forcingWeightB0081 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 81)

/-- The stored weights of the row `81` pass the kernel test. -/
theorem forcingWeight_check0081 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 81 forcingWeightA0081
      forcingWeightB0081 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `82`. Computed during
elaboration. -/
def forcingWeightA0082 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 82)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `82`. Computed during
elaboration. -/
def forcingWeightB0082 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 82)

/-- The stored weights of the row `82` pass the kernel test. -/
theorem forcingWeight_check0082 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 82 forcingWeightA0082
      forcingWeightB0082 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `83`. Computed during
elaboration. -/
def forcingWeightA0083 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 83)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `83`. Computed during
elaboration. -/
def forcingWeightB0083 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 83)

/-- The stored weights of the row `83` pass the kernel test. -/
theorem forcingWeight_check0083 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 83 forcingWeightA0083
      forcingWeightB0083 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `84`. Computed during
elaboration. -/
def forcingWeightA0084 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 84)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `84`. Computed during
elaboration. -/
def forcingWeightB0084 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 84)

/-- The stored weights of the row `84` pass the kernel test. -/
theorem forcingWeight_check0084 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 84 forcingWeightA0084
      forcingWeightB0084 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `85`. Computed during
elaboration. -/
def forcingWeightA0085 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 85)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `85`. Computed during
elaboration. -/
def forcingWeightB0085 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 85)

/-- The stored weights of the row `85` pass the kernel test. -/
theorem forcingWeight_check0085 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 85 forcingWeightA0085
      forcingWeightB0085 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `86`. Computed during
elaboration. -/
def forcingWeightA0086 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 86)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `86`. Computed during
elaboration. -/
def forcingWeightB0086 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 86)

/-- The stored weights of the row `86` pass the kernel test. -/
theorem forcingWeight_check0086 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 86 forcingWeightA0086
      forcingWeightB0086 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `87`. Computed during
elaboration. -/
def forcingWeightA0087 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 87)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `87`. Computed during
elaboration. -/
def forcingWeightB0087 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 87)

/-- The stored weights of the row `87` pass the kernel test. -/
theorem forcingWeight_check0087 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 87 forcingWeightA0087
      forcingWeightB0087 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `88`. Computed during
elaboration. -/
def forcingWeightA0088 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 88)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `88`. Computed during
elaboration. -/
def forcingWeightB0088 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 88)

/-- The stored weights of the row `88` pass the kernel test. -/
theorem forcingWeight_check0088 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 88 forcingWeightA0088
      forcingWeightB0088 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `89`. Computed during
elaboration. -/
def forcingWeightA0089 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 89)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `89`. Computed during
elaboration. -/
def forcingWeightB0089 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 89)

/-- The stored weights of the row `89` pass the kernel test. -/
theorem forcingWeight_check0089 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 89 forcingWeightA0089
      forcingWeightB0089 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `90`. Computed during
elaboration. -/
def forcingWeightA0090 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 90)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `90`. Computed during
elaboration. -/
def forcingWeightB0090 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 90)

/-- The stored weights of the row `90` pass the kernel test. -/
theorem forcingWeight_check0090 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 90 forcingWeightA0090
      forcingWeightB0090 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `91`. Computed during
elaboration. -/
def forcingWeightA0091 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 91)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `91`. Computed during
elaboration. -/
def forcingWeightB0091 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 91)

/-- The stored weights of the row `91` pass the kernel test. -/
theorem forcingWeight_check0091 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 91 forcingWeightA0091
      forcingWeightB0091 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `92`. Computed during
elaboration. -/
def forcingWeightA0092 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 92)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `92`. Computed during
elaboration. -/
def forcingWeightB0092 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 92)

/-- The stored weights of the row `92` pass the kernel test. -/
theorem forcingWeight_check0092 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 92 forcingWeightA0092
      forcingWeightB0092 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `93`. Computed during
elaboration. -/
def forcingWeightA0093 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 93)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `93`. Computed during
elaboration. -/
def forcingWeightB0093 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 93)

/-- The stored weights of the row `93` pass the kernel test. -/
theorem forcingWeight_check0093 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 93 forcingWeightA0093
      forcingWeightB0093 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `94`. Computed during
elaboration. -/
def forcingWeightA0094 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 94)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `94`. Computed during
elaboration. -/
def forcingWeightB0094 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 94)

/-- The stored weights of the row `94` pass the kernel test. -/
theorem forcingWeight_check0094 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 94 forcingWeightA0094
      forcingWeightB0094 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `95`. Computed during
elaboration. -/
def forcingWeightA0095 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 95)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `95`. Computed during
elaboration. -/
def forcingWeightB0095 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 95)

/-- The stored weights of the row `95` pass the kernel test. -/
theorem forcingWeight_check0095 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 95 forcingWeightA0095
      forcingWeightB0095 = true := by
  cega

/-- The stored numerators `a` of the rows `64` to `95`. -/
def forcingWeightAs02 : List ℕ := [
  forcingWeightA0064, forcingWeightA0065, forcingWeightA0066, forcingWeightA0067,
  forcingWeightA0068, forcingWeightA0069, forcingWeightA0070, forcingWeightA0071,
  forcingWeightA0072, forcingWeightA0073, forcingWeightA0074, forcingWeightA0075,
  forcingWeightA0076, forcingWeightA0077, forcingWeightA0078, forcingWeightA0079,
  forcingWeightA0080, forcingWeightA0081, forcingWeightA0082, forcingWeightA0083,
  forcingWeightA0084, forcingWeightA0085, forcingWeightA0086, forcingWeightA0087,
  forcingWeightA0088, forcingWeightA0089, forcingWeightA0090, forcingWeightA0091,
  forcingWeightA0092, forcingWeightA0093, forcingWeightA0094, forcingWeightA0095]

/-- The stored numerators `b` of the rows `64` to `95`. -/
def forcingWeightBs02 : List ℕ := [
  forcingWeightB0064, forcingWeightB0065, forcingWeightB0066, forcingWeightB0067,
  forcingWeightB0068, forcingWeightB0069, forcingWeightB0070, forcingWeightB0071,
  forcingWeightB0072, forcingWeightB0073, forcingWeightB0074, forcingWeightB0075,
  forcingWeightB0076, forcingWeightB0077, forcingWeightB0078, forcingWeightB0079,
  forcingWeightB0080, forcingWeightB0081, forcingWeightB0082, forcingWeightB0083,
  forcingWeightB0084, forcingWeightB0085, forcingWeightB0086, forcingWeightB0087,
  forcingWeightB0088, forcingWeightB0089, forcingWeightB0090, forcingWeightB0091,
  forcingWeightB0092, forcingWeightB0093, forcingWeightB0094, forcingWeightB0095]

/-- The rows `64` to `95` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check02 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (64 + r)
      (forcingWeightAs02.getD r 0) (forcingWeightBs02.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0064
  · exact forcingWeight_check0065
  · exact forcingWeight_check0066
  · exact forcingWeight_check0067
  · exact forcingWeight_check0068
  · exact forcingWeight_check0069
  · exact forcingWeight_check0070
  · exact forcingWeight_check0071
  · exact forcingWeight_check0072
  · exact forcingWeight_check0073
  · exact forcingWeight_check0074
  · exact forcingWeight_check0075
  · exact forcingWeight_check0076
  · exact forcingWeight_check0077
  · exact forcingWeight_check0078
  · exact forcingWeight_check0079
  · exact forcingWeight_check0080
  · exact forcingWeight_check0081
  · exact forcingWeight_check0082
  · exact forcingWeight_check0083
  · exact forcingWeight_check0084
  · exact forcingWeight_check0085
  · exact forcingWeight_check0086
  · exact forcingWeight_check0087
  · exact forcingWeight_check0088
  · exact forcingWeight_check0089
  · exact forcingWeight_check0090
  · exact forcingWeight_check0091
  · exact forcingWeight_check0092
  · exact forcingWeight_check0093
  · exact forcingWeight_check0094
  · exact forcingWeight_check0095

end NavierStokes.Nonuniqueness.Exact.November
