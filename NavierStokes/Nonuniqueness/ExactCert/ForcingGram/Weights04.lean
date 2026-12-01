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
# The weights of the rows `128` to `159` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `128` to `159`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0128` to `forcingWeightA0159`, `forcingWeightB0128` to
  `forcingWeightB0159`: the stored numerators.
* `forcingWeight_check0128` to `forcingWeight_check0159`: the rows pass the test.
* `forcingWeightAs04`, `forcingWeightBs04`, `forcingWeights_check04`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `128`. Computed during
elaboration. -/
def forcingWeightA0128 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 128)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `128`. Computed during
elaboration. -/
def forcingWeightB0128 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 128)

/-- The stored weights of the row `128` pass the kernel test. -/
theorem forcingWeight_check0128 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 128 forcingWeightA0128
      forcingWeightB0128 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `129`. Computed during
elaboration. -/
def forcingWeightA0129 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 129)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `129`. Computed during
elaboration. -/
def forcingWeightB0129 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 129)

/-- The stored weights of the row `129` pass the kernel test. -/
theorem forcingWeight_check0129 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 129 forcingWeightA0129
      forcingWeightB0129 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `130`. Computed during
elaboration. -/
def forcingWeightA0130 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 130)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `130`. Computed during
elaboration. -/
def forcingWeightB0130 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 130)

/-- The stored weights of the row `130` pass the kernel test. -/
theorem forcingWeight_check0130 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 130 forcingWeightA0130
      forcingWeightB0130 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `131`. Computed during
elaboration. -/
def forcingWeightA0131 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 131)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `131`. Computed during
elaboration. -/
def forcingWeightB0131 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 131)

/-- The stored weights of the row `131` pass the kernel test. -/
theorem forcingWeight_check0131 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 131 forcingWeightA0131
      forcingWeightB0131 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `132`. Computed during
elaboration. -/
def forcingWeightA0132 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 132)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `132`. Computed during
elaboration. -/
def forcingWeightB0132 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 132)

/-- The stored weights of the row `132` pass the kernel test. -/
theorem forcingWeight_check0132 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 132 forcingWeightA0132
      forcingWeightB0132 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `133`. Computed during
elaboration. -/
def forcingWeightA0133 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 133)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `133`. Computed during
elaboration. -/
def forcingWeightB0133 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 133)

/-- The stored weights of the row `133` pass the kernel test. -/
theorem forcingWeight_check0133 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 133 forcingWeightA0133
      forcingWeightB0133 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `134`. Computed during
elaboration. -/
def forcingWeightA0134 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 134)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `134`. Computed during
elaboration. -/
def forcingWeightB0134 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 134)

/-- The stored weights of the row `134` pass the kernel test. -/
theorem forcingWeight_check0134 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 134 forcingWeightA0134
      forcingWeightB0134 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `135`. Computed during
elaboration. -/
def forcingWeightA0135 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 135)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `135`. Computed during
elaboration. -/
def forcingWeightB0135 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 135)

/-- The stored weights of the row `135` pass the kernel test. -/
theorem forcingWeight_check0135 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 135 forcingWeightA0135
      forcingWeightB0135 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `136`. Computed during
elaboration. -/
def forcingWeightA0136 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 136)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `136`. Computed during
elaboration. -/
def forcingWeightB0136 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 136)

/-- The stored weights of the row `136` pass the kernel test. -/
theorem forcingWeight_check0136 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 136 forcingWeightA0136
      forcingWeightB0136 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `137`. Computed during
elaboration. -/
def forcingWeightA0137 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 137)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `137`. Computed during
elaboration. -/
def forcingWeightB0137 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 137)

/-- The stored weights of the row `137` pass the kernel test. -/
theorem forcingWeight_check0137 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 137 forcingWeightA0137
      forcingWeightB0137 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `138`. Computed during
elaboration. -/
def forcingWeightA0138 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 138)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `138`. Computed during
elaboration. -/
def forcingWeightB0138 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 138)

/-- The stored weights of the row `138` pass the kernel test. -/
theorem forcingWeight_check0138 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 138 forcingWeightA0138
      forcingWeightB0138 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `139`. Computed during
elaboration. -/
def forcingWeightA0139 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 139)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `139`. Computed during
elaboration. -/
def forcingWeightB0139 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 139)

/-- The stored weights of the row `139` pass the kernel test. -/
theorem forcingWeight_check0139 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 139 forcingWeightA0139
      forcingWeightB0139 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `140`. Computed during
elaboration. -/
def forcingWeightA0140 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 140)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `140`. Computed during
elaboration. -/
def forcingWeightB0140 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 140)

/-- The stored weights of the row `140` pass the kernel test. -/
theorem forcingWeight_check0140 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 140 forcingWeightA0140
      forcingWeightB0140 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `141`. Computed during
elaboration. -/
def forcingWeightA0141 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 141)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `141`. Computed during
elaboration. -/
def forcingWeightB0141 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 141)

/-- The stored weights of the row `141` pass the kernel test. -/
theorem forcingWeight_check0141 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 141 forcingWeightA0141
      forcingWeightB0141 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `142`. Computed during
elaboration. -/
def forcingWeightA0142 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 142)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `142`. Computed during
elaboration. -/
def forcingWeightB0142 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 142)

/-- The stored weights of the row `142` pass the kernel test. -/
theorem forcingWeight_check0142 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 142 forcingWeightA0142
      forcingWeightB0142 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `143`. Computed during
elaboration. -/
def forcingWeightA0143 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 143)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `143`. Computed during
elaboration. -/
def forcingWeightB0143 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 143)

/-- The stored weights of the row `143` pass the kernel test. -/
theorem forcingWeight_check0143 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 143 forcingWeightA0143
      forcingWeightB0143 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `144`. Computed during
elaboration. -/
def forcingWeightA0144 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 144)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `144`. Computed during
elaboration. -/
def forcingWeightB0144 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 144)

/-- The stored weights of the row `144` pass the kernel test. -/
theorem forcingWeight_check0144 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 144 forcingWeightA0144
      forcingWeightB0144 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `145`. Computed during
elaboration. -/
def forcingWeightA0145 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 145)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `145`. Computed during
elaboration. -/
def forcingWeightB0145 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 145)

/-- The stored weights of the row `145` pass the kernel test. -/
theorem forcingWeight_check0145 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 145 forcingWeightA0145
      forcingWeightB0145 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `146`. Computed during
elaboration. -/
def forcingWeightA0146 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 146)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `146`. Computed during
elaboration. -/
def forcingWeightB0146 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 146)

/-- The stored weights of the row `146` pass the kernel test. -/
theorem forcingWeight_check0146 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 146 forcingWeightA0146
      forcingWeightB0146 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `147`. Computed during
elaboration. -/
def forcingWeightA0147 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 147)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `147`. Computed during
elaboration. -/
def forcingWeightB0147 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 147)

/-- The stored weights of the row `147` pass the kernel test. -/
theorem forcingWeight_check0147 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 147 forcingWeightA0147
      forcingWeightB0147 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `148`. Computed during
elaboration. -/
def forcingWeightA0148 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 148)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `148`. Computed during
elaboration. -/
def forcingWeightB0148 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 148)

/-- The stored weights of the row `148` pass the kernel test. -/
theorem forcingWeight_check0148 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 148 forcingWeightA0148
      forcingWeightB0148 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `149`. Computed during
elaboration. -/
def forcingWeightA0149 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 149)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `149`. Computed during
elaboration. -/
def forcingWeightB0149 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 149)

/-- The stored weights of the row `149` pass the kernel test. -/
theorem forcingWeight_check0149 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 149 forcingWeightA0149
      forcingWeightB0149 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `150`. Computed during
elaboration. -/
def forcingWeightA0150 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 150)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `150`. Computed during
elaboration. -/
def forcingWeightB0150 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 150)

/-- The stored weights of the row `150` pass the kernel test. -/
theorem forcingWeight_check0150 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 150 forcingWeightA0150
      forcingWeightB0150 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `151`. Computed during
elaboration. -/
def forcingWeightA0151 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 151)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `151`. Computed during
elaboration. -/
def forcingWeightB0151 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 151)

/-- The stored weights of the row `151` pass the kernel test. -/
theorem forcingWeight_check0151 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 151 forcingWeightA0151
      forcingWeightB0151 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `152`. Computed during
elaboration. -/
def forcingWeightA0152 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 152)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `152`. Computed during
elaboration. -/
def forcingWeightB0152 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 152)

/-- The stored weights of the row `152` pass the kernel test. -/
theorem forcingWeight_check0152 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 152 forcingWeightA0152
      forcingWeightB0152 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `153`. Computed during
elaboration. -/
def forcingWeightA0153 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 153)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `153`. Computed during
elaboration. -/
def forcingWeightB0153 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 153)

/-- The stored weights of the row `153` pass the kernel test. -/
theorem forcingWeight_check0153 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 153 forcingWeightA0153
      forcingWeightB0153 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `154`. Computed during
elaboration. -/
def forcingWeightA0154 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 154)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `154`. Computed during
elaboration. -/
def forcingWeightB0154 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 154)

/-- The stored weights of the row `154` pass the kernel test. -/
theorem forcingWeight_check0154 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 154 forcingWeightA0154
      forcingWeightB0154 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `155`. Computed during
elaboration. -/
def forcingWeightA0155 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 155)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `155`. Computed during
elaboration. -/
def forcingWeightB0155 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 155)

/-- The stored weights of the row `155` pass the kernel test. -/
theorem forcingWeight_check0155 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 155 forcingWeightA0155
      forcingWeightB0155 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `156`. Computed during
elaboration. -/
def forcingWeightA0156 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 156)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `156`. Computed during
elaboration. -/
def forcingWeightB0156 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 156)

/-- The stored weights of the row `156` pass the kernel test. -/
theorem forcingWeight_check0156 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 156 forcingWeightA0156
      forcingWeightB0156 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `157`. Computed during
elaboration. -/
def forcingWeightA0157 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 157)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `157`. Computed during
elaboration. -/
def forcingWeightB0157 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 157)

/-- The stored weights of the row `157` pass the kernel test. -/
theorem forcingWeight_check0157 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 157 forcingWeightA0157
      forcingWeightB0157 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `158`. Computed during
elaboration. -/
def forcingWeightA0158 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 158)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `158`. Computed during
elaboration. -/
def forcingWeightB0158 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 158)

/-- The stored weights of the row `158` pass the kernel test. -/
theorem forcingWeight_check0158 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 158 forcingWeightA0158
      forcingWeightB0158 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `159`. Computed during
elaboration. -/
def forcingWeightA0159 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 159)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `159`. Computed during
elaboration. -/
def forcingWeightB0159 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 159)

/-- The stored weights of the row `159` pass the kernel test. -/
theorem forcingWeight_check0159 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 159 forcingWeightA0159
      forcingWeightB0159 = true := by
  cega

/-- The stored numerators `a` of the rows `128` to `159`. -/
def forcingWeightAs04 : List ℕ := [
  forcingWeightA0128, forcingWeightA0129, forcingWeightA0130, forcingWeightA0131,
  forcingWeightA0132, forcingWeightA0133, forcingWeightA0134, forcingWeightA0135,
  forcingWeightA0136, forcingWeightA0137, forcingWeightA0138, forcingWeightA0139,
  forcingWeightA0140, forcingWeightA0141, forcingWeightA0142, forcingWeightA0143,
  forcingWeightA0144, forcingWeightA0145, forcingWeightA0146, forcingWeightA0147,
  forcingWeightA0148, forcingWeightA0149, forcingWeightA0150, forcingWeightA0151,
  forcingWeightA0152, forcingWeightA0153, forcingWeightA0154, forcingWeightA0155,
  forcingWeightA0156, forcingWeightA0157, forcingWeightA0158, forcingWeightA0159]

/-- The stored numerators `b` of the rows `128` to `159`. -/
def forcingWeightBs04 : List ℕ := [
  forcingWeightB0128, forcingWeightB0129, forcingWeightB0130, forcingWeightB0131,
  forcingWeightB0132, forcingWeightB0133, forcingWeightB0134, forcingWeightB0135,
  forcingWeightB0136, forcingWeightB0137, forcingWeightB0138, forcingWeightB0139,
  forcingWeightB0140, forcingWeightB0141, forcingWeightB0142, forcingWeightB0143,
  forcingWeightB0144, forcingWeightB0145, forcingWeightB0146, forcingWeightB0147,
  forcingWeightB0148, forcingWeightB0149, forcingWeightB0150, forcingWeightB0151,
  forcingWeightB0152, forcingWeightB0153, forcingWeightB0154, forcingWeightB0155,
  forcingWeightB0156, forcingWeightB0157, forcingWeightB0158, forcingWeightB0159]

/-- The rows `128` to `159` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check04 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (128 + r)
      (forcingWeightAs04.getD r 0) (forcingWeightBs04.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0128
  · exact forcingWeight_check0129
  · exact forcingWeight_check0130
  · exact forcingWeight_check0131
  · exact forcingWeight_check0132
  · exact forcingWeight_check0133
  · exact forcingWeight_check0134
  · exact forcingWeight_check0135
  · exact forcingWeight_check0136
  · exact forcingWeight_check0137
  · exact forcingWeight_check0138
  · exact forcingWeight_check0139
  · exact forcingWeight_check0140
  · exact forcingWeight_check0141
  · exact forcingWeight_check0142
  · exact forcingWeight_check0143
  · exact forcingWeight_check0144
  · exact forcingWeight_check0145
  · exact forcingWeight_check0146
  · exact forcingWeight_check0147
  · exact forcingWeight_check0148
  · exact forcingWeight_check0149
  · exact forcingWeight_check0150
  · exact forcingWeight_check0151
  · exact forcingWeight_check0152
  · exact forcingWeight_check0153
  · exact forcingWeight_check0154
  · exact forcingWeight_check0155
  · exact forcingWeight_check0156
  · exact forcingWeight_check0157
  · exact forcingWeight_check0158
  · exact forcingWeight_check0159

end NavierStokes.Nonuniqueness.Exact.November
