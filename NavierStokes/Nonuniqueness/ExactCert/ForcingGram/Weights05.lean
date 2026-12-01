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
# The weights of the rows `160` to `191` of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) from its rows needs, for the row
`β_j = (j + 1) π / 2424`, numbers above `w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)` with the two
weights of the orbit of the row. Which numbers are stored for the rows `160` to `191`?

## The idea

For each row two numerators over `2⁸⁰` are computed by compiled code when this module is
elaborated (`orbitWeightA`, `orbitWeightB`), and the kernel tests them with `orbitWeightCheck`:
it encloses the two weights of the minus orbit from the words of the table of the mesh `1212`
with 20 guard bits. Each row is one declaration, because the kernel keeps every word it reads
until the end of a declaration.

## Main results

All for one example, the mesh `1212`.

* `forcingWeightA0160` to `forcingWeightA0191`, `forcingWeightB0160` to
  `forcingWeightB0191`: the stored numerators.
* `forcingWeight_check0160` to `forcingWeight_check0191`: the rows pass the test.
* `forcingWeightAs05`, `forcingWeightBs05`, `forcingWeights_check05`: the same as lists and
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

/-- The numerator over `2⁸⁰` of the weight `a` of the row `160`. Computed during
elaboration. -/
def forcingWeightA0160 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 160)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `160`. Computed during
elaboration. -/
def forcingWeightB0160 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 160)

/-- The stored weights of the row `160` pass the kernel test. -/
theorem forcingWeight_check0160 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 160 forcingWeightA0160
      forcingWeightB0160 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `161`. Computed during
elaboration. -/
def forcingWeightA0161 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 161)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `161`. Computed during
elaboration. -/
def forcingWeightB0161 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 161)

/-- The stored weights of the row `161` pass the kernel test. -/
theorem forcingWeight_check0161 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 161 forcingWeightA0161
      forcingWeightB0161 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `162`. Computed during
elaboration. -/
def forcingWeightA0162 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 162)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `162`. Computed during
elaboration. -/
def forcingWeightB0162 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 162)

/-- The stored weights of the row `162` pass the kernel test. -/
theorem forcingWeight_check0162 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 162 forcingWeightA0162
      forcingWeightB0162 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `163`. Computed during
elaboration. -/
def forcingWeightA0163 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 163)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `163`. Computed during
elaboration. -/
def forcingWeightB0163 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 163)

/-- The stored weights of the row `163` pass the kernel test. -/
theorem forcingWeight_check0163 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 163 forcingWeightA0163
      forcingWeightB0163 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `164`. Computed during
elaboration. -/
def forcingWeightA0164 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 164)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `164`. Computed during
elaboration. -/
def forcingWeightB0164 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 164)

/-- The stored weights of the row `164` pass the kernel test. -/
theorem forcingWeight_check0164 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 164 forcingWeightA0164
      forcingWeightB0164 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `165`. Computed during
elaboration. -/
def forcingWeightA0165 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 165)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `165`. Computed during
elaboration. -/
def forcingWeightB0165 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 165)

/-- The stored weights of the row `165` pass the kernel test. -/
theorem forcingWeight_check0165 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 165 forcingWeightA0165
      forcingWeightB0165 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `166`. Computed during
elaboration. -/
def forcingWeightA0166 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 166)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `166`. Computed during
elaboration. -/
def forcingWeightB0166 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 166)

/-- The stored weights of the row `166` pass the kernel test. -/
theorem forcingWeight_check0166 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 166 forcingWeightA0166
      forcingWeightB0166 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `167`. Computed during
elaboration. -/
def forcingWeightA0167 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 167)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `167`. Computed during
elaboration. -/
def forcingWeightB0167 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 167)

/-- The stored weights of the row `167` pass the kernel test. -/
theorem forcingWeight_check0167 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 167 forcingWeightA0167
      forcingWeightB0167 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `168`. Computed during
elaboration. -/
def forcingWeightA0168 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 168)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `168`. Computed during
elaboration. -/
def forcingWeightB0168 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 168)

/-- The stored weights of the row `168` pass the kernel test. -/
theorem forcingWeight_check0168 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 168 forcingWeightA0168
      forcingWeightB0168 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `169`. Computed during
elaboration. -/
def forcingWeightA0169 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 169)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `169`. Computed during
elaboration. -/
def forcingWeightB0169 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 169)

/-- The stored weights of the row `169` pass the kernel test. -/
theorem forcingWeight_check0169 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 169 forcingWeightA0169
      forcingWeightB0169 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `170`. Computed during
elaboration. -/
def forcingWeightA0170 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 170)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `170`. Computed during
elaboration. -/
def forcingWeightB0170 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 170)

/-- The stored weights of the row `170` pass the kernel test. -/
theorem forcingWeight_check0170 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 170 forcingWeightA0170
      forcingWeightB0170 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `171`. Computed during
elaboration. -/
def forcingWeightA0171 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 171)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `171`. Computed during
elaboration. -/
def forcingWeightB0171 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 171)

/-- The stored weights of the row `171` pass the kernel test. -/
theorem forcingWeight_check0171 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 171 forcingWeightA0171
      forcingWeightB0171 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `172`. Computed during
elaboration. -/
def forcingWeightA0172 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 172)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `172`. Computed during
elaboration. -/
def forcingWeightB0172 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 172)

/-- The stored weights of the row `172` pass the kernel test. -/
theorem forcingWeight_check0172 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 172 forcingWeightA0172
      forcingWeightB0172 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `173`. Computed during
elaboration. -/
def forcingWeightA0173 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 173)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `173`. Computed during
elaboration. -/
def forcingWeightB0173 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 173)

/-- The stored weights of the row `173` pass the kernel test. -/
theorem forcingWeight_check0173 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 173 forcingWeightA0173
      forcingWeightB0173 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `174`. Computed during
elaboration. -/
def forcingWeightA0174 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 174)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `174`. Computed during
elaboration. -/
def forcingWeightB0174 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 174)

/-- The stored weights of the row `174` pass the kernel test. -/
theorem forcingWeight_check0174 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 174 forcingWeightA0174
      forcingWeightB0174 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `175`. Computed during
elaboration. -/
def forcingWeightA0175 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 175)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `175`. Computed during
elaboration. -/
def forcingWeightB0175 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 175)

/-- The stored weights of the row `175` pass the kernel test. -/
theorem forcingWeight_check0175 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 175 forcingWeightA0175
      forcingWeightB0175 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `176`. Computed during
elaboration. -/
def forcingWeightA0176 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 176)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `176`. Computed during
elaboration. -/
def forcingWeightB0176 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 176)

/-- The stored weights of the row `176` pass the kernel test. -/
theorem forcingWeight_check0176 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 176 forcingWeightA0176
      forcingWeightB0176 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `177`. Computed during
elaboration. -/
def forcingWeightA0177 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 177)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `177`. Computed during
elaboration. -/
def forcingWeightB0177 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 177)

/-- The stored weights of the row `177` pass the kernel test. -/
theorem forcingWeight_check0177 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 177 forcingWeightA0177
      forcingWeightB0177 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `178`. Computed during
elaboration. -/
def forcingWeightA0178 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 178)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `178`. Computed during
elaboration. -/
def forcingWeightB0178 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 178)

/-- The stored weights of the row `178` pass the kernel test. -/
theorem forcingWeight_check0178 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 178 forcingWeightA0178
      forcingWeightB0178 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `179`. Computed during
elaboration. -/
def forcingWeightA0179 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 179)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `179`. Computed during
elaboration. -/
def forcingWeightB0179 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 179)

/-- The stored weights of the row `179` pass the kernel test. -/
theorem forcingWeight_check0179 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 179 forcingWeightA0179
      forcingWeightB0179 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `180`. Computed during
elaboration. -/
def forcingWeightA0180 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 180)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `180`. Computed during
elaboration. -/
def forcingWeightB0180 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 180)

/-- The stored weights of the row `180` pass the kernel test. -/
theorem forcingWeight_check0180 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 180 forcingWeightA0180
      forcingWeightB0180 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `181`. Computed during
elaboration. -/
def forcingWeightA0181 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 181)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `181`. Computed during
elaboration. -/
def forcingWeightB0181 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 181)

/-- The stored weights of the row `181` pass the kernel test. -/
theorem forcingWeight_check0181 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 181 forcingWeightA0181
      forcingWeightB0181 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `182`. Computed during
elaboration. -/
def forcingWeightA0182 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 182)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `182`. Computed during
elaboration. -/
def forcingWeightB0182 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 182)

/-- The stored weights of the row `182` pass the kernel test. -/
theorem forcingWeight_check0182 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 182 forcingWeightA0182
      forcingWeightB0182 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `183`. Computed during
elaboration. -/
def forcingWeightA0183 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 183)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `183`. Computed during
elaboration. -/
def forcingWeightB0183 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 183)

/-- The stored weights of the row `183` pass the kernel test. -/
theorem forcingWeight_check0183 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 183 forcingWeightA0183
      forcingWeightB0183 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `184`. Computed during
elaboration. -/
def forcingWeightA0184 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 184)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `184`. Computed during
elaboration. -/
def forcingWeightB0184 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 184)

/-- The stored weights of the row `184` pass the kernel test. -/
theorem forcingWeight_check0184 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 184 forcingWeightA0184
      forcingWeightB0184 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `185`. Computed during
elaboration. -/
def forcingWeightA0185 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 185)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `185`. Computed during
elaboration. -/
def forcingWeightB0185 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 185)

/-- The stored weights of the row `185` pass the kernel test. -/
theorem forcingWeight_check0185 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 185 forcingWeightA0185
      forcingWeightB0185 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `186`. Computed during
elaboration. -/
def forcingWeightA0186 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 186)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `186`. Computed during
elaboration. -/
def forcingWeightB0186 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 186)

/-- The stored weights of the row `186` pass the kernel test. -/
theorem forcingWeight_check0186 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 186 forcingWeightA0186
      forcingWeightB0186 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `187`. Computed during
elaboration. -/
def forcingWeightA0187 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 187)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `187`. Computed during
elaboration. -/
def forcingWeightB0187 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 187)

/-- The stored weights of the row `187` pass the kernel test. -/
theorem forcingWeight_check0187 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 187 forcingWeightA0187
      forcingWeightB0187 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `188`. Computed during
elaboration. -/
def forcingWeightA0188 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 188)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `188`. Computed during
elaboration. -/
def forcingWeightB0188 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 188)

/-- The stored weights of the row `188` pass the kernel test. -/
theorem forcingWeight_check0188 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 188 forcingWeightA0188
      forcingWeightB0188 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `189`. Computed during
elaboration. -/
def forcingWeightA0189 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 189)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `189`. Computed during
elaboration. -/
def forcingWeightB0189 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 189)

/-- The stored weights of the row `189` pass the kernel test. -/
theorem forcingWeight_check0189 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 189 forcingWeightA0189
      forcingWeightB0189 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `190`. Computed during
elaboration. -/
def forcingWeightA0190 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 190)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `190`. Computed during
elaboration. -/
def forcingWeightB0190 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 190)

/-- The stored weights of the row `190` pass the kernel test. -/
theorem forcingWeight_check0190 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 190 forcingWeightA0190
      forcingWeightB0190 = true := by
  cega

/-- The numerator over `2⁸⁰` of the weight `a` of the row `191`. Computed during
elaboration. -/
def forcingWeightA0191 : ℕ :=
  computed_nat% (orbitWeightA 1212 trigTableLiteral1212 20 (2 ^ 80) 191)

/-- The numerator over `2⁸⁰` of the weight `b` of the row `191`. Computed during
elaboration. -/
def forcingWeightB0191 : ℕ :=
  computed_nat% (orbitWeightB 1212 trigTableLiteral1212 20 (2 ^ 80) 191)

/-- The stored weights of the row `191` pass the kernel test. -/
theorem forcingWeight_check0191 :
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) 191 forcingWeightA0191
      forcingWeightB0191 = true := by
  cega

/-- The stored numerators `a` of the rows `160` to `191`. -/
def forcingWeightAs05 : List ℕ := [
  forcingWeightA0160, forcingWeightA0161, forcingWeightA0162, forcingWeightA0163,
  forcingWeightA0164, forcingWeightA0165, forcingWeightA0166, forcingWeightA0167,
  forcingWeightA0168, forcingWeightA0169, forcingWeightA0170, forcingWeightA0171,
  forcingWeightA0172, forcingWeightA0173, forcingWeightA0174, forcingWeightA0175,
  forcingWeightA0176, forcingWeightA0177, forcingWeightA0178, forcingWeightA0179,
  forcingWeightA0180, forcingWeightA0181, forcingWeightA0182, forcingWeightA0183,
  forcingWeightA0184, forcingWeightA0185, forcingWeightA0186, forcingWeightA0187,
  forcingWeightA0188, forcingWeightA0189, forcingWeightA0190, forcingWeightA0191]

/-- The stored numerators `b` of the rows `160` to `191`. -/
def forcingWeightBs05 : List ℕ := [
  forcingWeightB0160, forcingWeightB0161, forcingWeightB0162, forcingWeightB0163,
  forcingWeightB0164, forcingWeightB0165, forcingWeightB0166, forcingWeightB0167,
  forcingWeightB0168, forcingWeightB0169, forcingWeightB0170, forcingWeightB0171,
  forcingWeightB0172, forcingWeightB0173, forcingWeightB0174, forcingWeightB0175,
  forcingWeightB0176, forcingWeightB0177, forcingWeightB0178, forcingWeightB0179,
  forcingWeightB0180, forcingWeightB0181, forcingWeightB0182, forcingWeightB0183,
  forcingWeightB0184, forcingWeightB0185, forcingWeightB0186, forcingWeightB0187,
  forcingWeightB0188, forcingWeightB0189, forcingWeightB0190, forcingWeightB0191]

/-- The rows `160` to `191` pass the kernel test with the stored numerators. -/
theorem forcingWeights_check05 : ∀ r < 32,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) (160 + r)
      (forcingWeightAs05.getD r 0) (forcingWeightBs05.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingWeight_check0160
  · exact forcingWeight_check0161
  · exact forcingWeight_check0162
  · exact forcingWeight_check0163
  · exact forcingWeight_check0164
  · exact forcingWeight_check0165
  · exact forcingWeight_check0166
  · exact forcingWeight_check0167
  · exact forcingWeight_check0168
  · exact forcingWeight_check0169
  · exact forcingWeight_check0170
  · exact forcingWeight_check0171
  · exact forcingWeight_check0172
  · exact forcingWeight_check0173
  · exact forcingWeight_check0174
  · exact forcingWeight_check0175
  · exact forcingWeight_check0176
  · exact forcingWeight_check0177
  · exact forcingWeight_check0178
  · exact forcingWeight_check0179
  · exact forcingWeight_check0180
  · exact forcingWeight_check0181
  · exact forcingWeight_check0182
  · exact forcingWeight_check0183
  · exact forcingWeight_check0184
  · exact forcingWeight_check0185
  · exact forcingWeight_check0186
  · exact forcingWeight_check0187
  · exact forcingWeight_check0188
  · exact forcingWeight_check0189
  · exact forcingWeight_check0190
  · exact forcingWeight_check0191

end NavierStokes.Nonuniqueness.Exact.November
