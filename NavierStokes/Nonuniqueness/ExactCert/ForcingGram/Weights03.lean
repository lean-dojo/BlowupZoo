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
# The weights of the rows `96` to `127` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `96` to `127`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0096` to `forcingWeightA0127`, `forcingWeightB0096` to
  `forcingWeightB0127`: the stored numerators.
* `forcingWeight_check0096` to `forcingWeight_check0127`: the rows pass the test.
* `forcingWeightAs03`, `forcingWeightBs03`, `forcingWeights_check03`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `96`. Computed during
elaboration. -/
def forcingWeightA0096 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 96)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `96`. Computed during
elaboration. -/
def forcingWeightB0096 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 96)

/-- The stored weights of the row `96` pass the kernel test. -/
theorem forcingWeight_check0096 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 96 forcingWeightA0096
      forcingWeightB0096 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `97`. Computed during
elaboration. -/
def forcingWeightA0097 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 97)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `97`. Computed during
elaboration. -/
def forcingWeightB0097 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 97)

/-- The stored weights of the row `97` pass the kernel test. -/
theorem forcingWeight_check0097 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 97 forcingWeightA0097
      forcingWeightB0097 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `98`. Computed during
elaboration. -/
def forcingWeightA0098 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 98)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `98`. Computed during
elaboration. -/
def forcingWeightB0098 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 98)

/-- The stored weights of the row `98` pass the kernel test. -/
theorem forcingWeight_check0098 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 98 forcingWeightA0098
      forcingWeightB0098 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `99`. Computed during
elaboration. -/
def forcingWeightA0099 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 99)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `99`. Computed during
elaboration. -/
def forcingWeightB0099 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 99)

/-- The stored weights of the row `99` pass the kernel test. -/
theorem forcingWeight_check0099 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 99 forcingWeightA0099
      forcingWeightB0099 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `100`. Computed during
elaboration. -/
def forcingWeightA0100 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 100)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `100`. Computed during
elaboration. -/
def forcingWeightB0100 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 100)

/-- The stored weights of the row `100` pass the kernel test. -/
theorem forcingWeight_check0100 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 100 forcingWeightA0100
      forcingWeightB0100 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `101`. Computed during
elaboration. -/
def forcingWeightA0101 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 101)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `101`. Computed during
elaboration. -/
def forcingWeightB0101 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 101)

/-- The stored weights of the row `101` pass the kernel test. -/
theorem forcingWeight_check0101 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 101 forcingWeightA0101
      forcingWeightB0101 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `102`. Computed during
elaboration. -/
def forcingWeightA0102 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 102)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `102`. Computed during
elaboration. -/
def forcingWeightB0102 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 102)

/-- The stored weights of the row `102` pass the kernel test. -/
theorem forcingWeight_check0102 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 102 forcingWeightA0102
      forcingWeightB0102 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `103`. Computed during
elaboration. -/
def forcingWeightA0103 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 103)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `103`. Computed during
elaboration. -/
def forcingWeightB0103 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 103)

/-- The stored weights of the row `103` pass the kernel test. -/
theorem forcingWeight_check0103 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 103 forcingWeightA0103
      forcingWeightB0103 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `104`. Computed during
elaboration. -/
def forcingWeightA0104 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 104)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `104`. Computed during
elaboration. -/
def forcingWeightB0104 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 104)

/-- The stored weights of the row `104` pass the kernel test. -/
theorem forcingWeight_check0104 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 104 forcingWeightA0104
      forcingWeightB0104 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `105`. Computed during
elaboration. -/
def forcingWeightA0105 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 105)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `105`. Computed during
elaboration. -/
def forcingWeightB0105 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 105)

/-- The stored weights of the row `105` pass the kernel test. -/
theorem forcingWeight_check0105 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 105 forcingWeightA0105
      forcingWeightB0105 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `106`. Computed during
elaboration. -/
def forcingWeightA0106 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 106)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `106`. Computed during
elaboration. -/
def forcingWeightB0106 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 106)

/-- The stored weights of the row `106` pass the kernel test. -/
theorem forcingWeight_check0106 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 106 forcingWeightA0106
      forcingWeightB0106 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `107`. Computed during
elaboration. -/
def forcingWeightA0107 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 107)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `107`. Computed during
elaboration. -/
def forcingWeightB0107 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 107)

/-- The stored weights of the row `107` pass the kernel test. -/
theorem forcingWeight_check0107 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 107 forcingWeightA0107
      forcingWeightB0107 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `108`. Computed during
elaboration. -/
def forcingWeightA0108 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 108)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `108`. Computed during
elaboration. -/
def forcingWeightB0108 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 108)

/-- The stored weights of the row `108` pass the kernel test. -/
theorem forcingWeight_check0108 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 108 forcingWeightA0108
      forcingWeightB0108 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `109`. Computed during
elaboration. -/
def forcingWeightA0109 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 109)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `109`. Computed during
elaboration. -/
def forcingWeightB0109 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 109)

/-- The stored weights of the row `109` pass the kernel test. -/
theorem forcingWeight_check0109 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 109 forcingWeightA0109
      forcingWeightB0109 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `110`. Computed during
elaboration. -/
def forcingWeightA0110 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 110)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `110`. Computed during
elaboration. -/
def forcingWeightB0110 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 110)

/-- The stored weights of the row `110` pass the kernel test. -/
theorem forcingWeight_check0110 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 110 forcingWeightA0110
      forcingWeightB0110 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `111`. Computed during
elaboration. -/
def forcingWeightA0111 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 111)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `111`. Computed during
elaboration. -/
def forcingWeightB0111 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 111)

/-- The stored weights of the row `111` pass the kernel test. -/
theorem forcingWeight_check0111 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 111 forcingWeightA0111
      forcingWeightB0111 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `112`. Computed during
elaboration. -/
def forcingWeightA0112 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 112)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `112`. Computed during
elaboration. -/
def forcingWeightB0112 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 112)

/-- The stored weights of the row `112` pass the kernel test. -/
theorem forcingWeight_check0112 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 112 forcingWeightA0112
      forcingWeightB0112 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `113`. Computed during
elaboration. -/
def forcingWeightA0113 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 113)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `113`. Computed during
elaboration. -/
def forcingWeightB0113 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 113)

/-- The stored weights of the row `113` pass the kernel test. -/
theorem forcingWeight_check0113 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 113 forcingWeightA0113
      forcingWeightB0113 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `114`. Computed during
elaboration. -/
def forcingWeightA0114 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 114)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `114`. Computed during
elaboration. -/
def forcingWeightB0114 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 114)

/-- The stored weights of the row `114` pass the kernel test. -/
theorem forcingWeight_check0114 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 114 forcingWeightA0114
      forcingWeightB0114 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `115`. Computed during
elaboration. -/
def forcingWeightA0115 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 115)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `115`. Computed during
elaboration. -/
def forcingWeightB0115 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 115)

/-- The stored weights of the row `115` pass the kernel test. -/
theorem forcingWeight_check0115 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 115 forcingWeightA0115
      forcingWeightB0115 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `116`. Computed during
elaboration. -/
def forcingWeightA0116 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 116)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `116`. Computed during
elaboration. -/
def forcingWeightB0116 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 116)

/-- The stored weights of the row `116` pass the kernel test. -/
theorem forcingWeight_check0116 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 116 forcingWeightA0116
      forcingWeightB0116 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `117`. Computed during
elaboration. -/
def forcingWeightA0117 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 117)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `117`. Computed during
elaboration. -/
def forcingWeightB0117 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 117)

/-- The stored weights of the row `117` pass the kernel test. -/
theorem forcingWeight_check0117 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 117 forcingWeightA0117
      forcingWeightB0117 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `118`. Computed during
elaboration. -/
def forcingWeightA0118 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 118)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `118`. Computed during
elaboration. -/
def forcingWeightB0118 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 118)

/-- The stored weights of the row `118` pass the kernel test. -/
theorem forcingWeight_check0118 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 118 forcingWeightA0118
      forcingWeightB0118 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `119`. Computed during
elaboration. -/
def forcingWeightA0119 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 119)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `119`. Computed during
elaboration. -/
def forcingWeightB0119 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 119)

/-- The stored weights of the row `119` pass the kernel test. -/
theorem forcingWeight_check0119 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 119 forcingWeightA0119
      forcingWeightB0119 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `120`. Computed during
elaboration. -/
def forcingWeightA0120 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 120)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `120`. Computed during
elaboration. -/
def forcingWeightB0120 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 120)

/-- The stored weights of the row `120` pass the kernel test. -/
theorem forcingWeight_check0120 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 120 forcingWeightA0120
      forcingWeightB0120 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `121`. Computed during
elaboration. -/
def forcingWeightA0121 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 121)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `121`. Computed during
elaboration. -/
def forcingWeightB0121 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 121)

/-- The stored weights of the row `121` pass the kernel test. -/
theorem forcingWeight_check0121 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 121 forcingWeightA0121
      forcingWeightB0121 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `122`. Computed during
elaboration. -/
def forcingWeightA0122 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 122)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `122`. Computed during
elaboration. -/
def forcingWeightB0122 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 122)

/-- The stored weights of the row `122` pass the kernel test. -/
theorem forcingWeight_check0122 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 122 forcingWeightA0122
      forcingWeightB0122 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `123`. Computed during
elaboration. -/
def forcingWeightA0123 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 123)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `123`. Computed during
elaboration. -/
def forcingWeightB0123 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 123)

/-- The stored weights of the row `123` pass the kernel test. -/
theorem forcingWeight_check0123 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 123 forcingWeightA0123
      forcingWeightB0123 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `124`. Computed during
elaboration. -/
def forcingWeightA0124 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 124)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `124`. Computed during
elaboration. -/
def forcingWeightB0124 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 124)

/-- The stored weights of the row `124` pass the kernel test. -/
theorem forcingWeight_check0124 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 124 forcingWeightA0124
      forcingWeightB0124 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `125`. Computed during
elaboration. -/
def forcingWeightA0125 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 125)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `125`. Computed during
elaboration. -/
def forcingWeightB0125 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 125)

/-- The stored weights of the row `125` pass the kernel test. -/
theorem forcingWeight_check0125 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 125 forcingWeightA0125
      forcingWeightB0125 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `126`. Computed during
elaboration. -/
def forcingWeightA0126 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 126)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `126`. Computed during
elaboration. -/
def forcingWeightB0126 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 126)

/-- The stored weights of the row `126` pass the kernel test. -/
theorem forcingWeight_check0126 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 126 forcingWeightA0126
      forcingWeightB0126 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `127`. Computed during
elaboration. -/
def forcingWeightA0127 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 127)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `127`. Computed during
elaboration. -/
def forcingWeightB0127 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 127)

/-- The stored weights of the row `127` pass the kernel test. -/
theorem forcingWeight_check0127 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 127 forcingWeightA0127
      forcingWeightB0127 = true := by
  cega

/-- The stored numerators `a` of the rows `96` to `127`. -/
def forcingWeightAs03 : List ℕ := [
  forcingWeightA0096, forcingWeightA0097, forcingWeightA0098, forcingWeightA0099,
  forcingWeightA0100, forcingWeightA0101, forcingWeightA0102, forcingWeightA0103,
  forcingWeightA0104, forcingWeightA0105, forcingWeightA0106, forcingWeightA0107,
  forcingWeightA0108, forcingWeightA0109, forcingWeightA0110, forcingWeightA0111,
  forcingWeightA0112, forcingWeightA0113, forcingWeightA0114, forcingWeightA0115,
  forcingWeightA0116, forcingWeightA0117, forcingWeightA0118, forcingWeightA0119,
  forcingWeightA0120, forcingWeightA0121, forcingWeightA0122, forcingWeightA0123,
  forcingWeightA0124, forcingWeightA0125, forcingWeightA0126, forcingWeightA0127]

/-- The stored numerators `b` of the rows `96` to `127`. -/
def forcingWeightBs03 : List ℕ := [
  forcingWeightB0096, forcingWeightB0097, forcingWeightB0098, forcingWeightB0099,
  forcingWeightB0100, forcingWeightB0101, forcingWeightB0102, forcingWeightB0103,
  forcingWeightB0104, forcingWeightB0105, forcingWeightB0106, forcingWeightB0107,
  forcingWeightB0108, forcingWeightB0109, forcingWeightB0110, forcingWeightB0111,
  forcingWeightB0112, forcingWeightB0113, forcingWeightB0114, forcingWeightB0115,
  forcingWeightB0116, forcingWeightB0117, forcingWeightB0118, forcingWeightB0119,
  forcingWeightB0120, forcingWeightB0121, forcingWeightB0122, forcingWeightB0123,
  forcingWeightB0124, forcingWeightB0125, forcingWeightB0126, forcingWeightB0127]

/-- The rows `96` to `127` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check03 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (96 + r)
      (forcingWeightAs03.getD r 0) (forcingWeightBs03.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0096
  · exact forcingWeight_check0097
  · exact forcingWeight_check0098
  · exact forcingWeight_check0099
  · exact forcingWeight_check0100
  · exact forcingWeight_check0101
  · exact forcingWeight_check0102
  · exact forcingWeight_check0103
  · exact forcingWeight_check0104
  · exact forcingWeight_check0105
  · exact forcingWeight_check0106
  · exact forcingWeight_check0107
  · exact forcingWeight_check0108
  · exact forcingWeight_check0109
  · exact forcingWeight_check0110
  · exact forcingWeight_check0111
  · exact forcingWeight_check0112
  · exact forcingWeight_check0113
  · exact forcingWeight_check0114
  · exact forcingWeight_check0115
  · exact forcingWeight_check0116
  · exact forcingWeight_check0117
  · exact forcingWeight_check0118
  · exact forcingWeight_check0119
  · exact forcingWeight_check0120
  · exact forcingWeight_check0121
  · exact forcingWeight_check0122
  · exact forcingWeight_check0123
  · exact forcingWeight_check0124
  · exact forcingWeight_check0125
  · exact forcingWeight_check0126
  · exact forcingWeight_check0127

end NavierStokes.Nonuniqueness.Exact.November
