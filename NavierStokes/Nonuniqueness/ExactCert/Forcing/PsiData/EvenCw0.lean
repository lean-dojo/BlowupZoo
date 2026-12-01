/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberNumerators
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberNumerators

/-!
# Group rows of the even November eigenvectors, part 0

## Motivation

Level 8's kernel of the rows of the fields reads, for every group of ball modes of one kind and
degree, one packed row of the coefficients of the fields on the modes of the group. Which rows are
they for the even eigenvectors of `eig.mat` of Hou, Wang and Yang (arXiv:2509.25116v3, Section
6.3, pp. 63-64)?

## The idea

The row of a group is level 8's `groupCwRow` of the coefficients
`rowCw evenRadialMode evenPsiNum`: the numerator of the signed coordinate on the grid `2⁻⁹⁶` times
the weight of the mode on the grid `2⁻⁶⁴`, `18` fields at the field stride `20`. Each row is
computed when the module is elaborated and stored with a bias as one natural number, and the
kernel checks that the stored number is the row.

## Main results

All for one example, the even eigenvectors of the November data.

* `evenPsiCwLit0` to `evenPsiCwLit9` with their equations `evenPsiCwLit0_eq` to
  `evenPsiCwLit9_eq`: the rows of the even groups `0` to `9`.

## Relations

`rowCw` is of `Exact/Forcing/RowPrograms.lean`, `evenPsiNum` of
`Exact/Forcing/NovemberNumerators.lean`, `groupCwRow` and `wfixOf` are level 8's
(`Ball/QGram/SectorData.lean`). Level 8's rows for its own eigenvectors are in
`Ball/QGram/GroupData/`. `Sectors.lean` of this folder collects the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-psi-data.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The group row of even group `0` (modes `0`, …, `30`) of the November eigenvectors, plus the
bias. -/
def evenPsiCwLit0 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 0 31) (zBias 256 (20 * 31))))

/-- The stored even group `0` (kind `meridional`, degree `2`, modes `0 ≤ k < 31`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (20 * 31)`: `18` fields at the field stride `20`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit0_eq :
    (evenPsiCwLit0 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 0 31) (zBias 256 (20 * 31)) := by
  cega

/-- The group row of even group `1` (modes `31`, …, `60`) of the November eigenvectors, plus the
bias. -/
def evenPsiCwLit1 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 31 30) (zBias 256 (20 * 30))))

/-- The stored even group `1` (kind `meridional`, degree `4`, modes `31 ≤ k < 61`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (20 * 30)`: `18` fields at the field stride `20`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit1_eq :
    (evenPsiCwLit1 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 31 30) (zBias 256 (20 * 30)) := by
  cega

/-- The group row of even group `2` (modes `61`, …, `89`) of the November eigenvectors, plus the
bias. -/
def evenPsiCwLit2 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 61 29) (zBias 256 (20 * 29))))

/-- The stored even group `2` (kind `meridional`, degree `6`, modes `61 ≤ k < 90`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (20 * 29)`: `18` fields at the field stride `20`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit2_eq :
    (evenPsiCwLit2 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 61 29) (zBias 256 (20 * 29)) := by
  cega

/-- The group row of even group `3` (modes `90`, …, `117`) of the November eigenvectors, plus the
bias. -/
def evenPsiCwLit3 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 90 28) (zBias 256 (20 * 28))))

/-- The stored even group `3` (kind `meridional`, degree `8`, modes `90 ≤ k < 118`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (20 * 28)`: `18` fields at the field stride `20`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit3_eq :
    (evenPsiCwLit3 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 90 28) (zBias 256 (20 * 28)) := by
  cega

/-- The group row of even group `4` (modes `118`, …, `145`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit4 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 118 28) (zBias 256 (20 * 28))))

/-- The stored even group `4` (kind `meridional`, degree `10`, modes `118 ≤ k < 146`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 28)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit4_eq :
    (evenPsiCwLit4 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 118 28) (zBias 256 (20 * 28)) := by
  cega

/-- The group row of even group `5` (modes `146`, …, `172`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit5 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 146 27) (zBias 256 (20 * 27))))

/-- The stored even group `5` (kind `meridional`, degree `12`, modes `146 ≤ k < 173`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit5_eq :
    (evenPsiCwLit5 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 146 27) (zBias 256 (20 * 27)) := by
  cega

/-- The group row of even group `6` (modes `173`, …, `198`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit6 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 173 26) (zBias 256 (20 * 26))))

/-- The stored even group `6` (kind `meridional`, degree `14`, modes `173 ≤ k < 199`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 26)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit6_eq :
    (evenPsiCwLit6 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 173 26) (zBias 256 (20 * 26)) := by
  cega

/-- The group row of even group `7` (modes `199`, …, `223`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit7 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 199 25) (zBias 256 (20 * 25))))

/-- The stored even group `7` (kind `meridional`, degree `16`, modes `199 ≤ k < 224`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 25)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit7_eq :
    (evenPsiCwLit7 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 199 25) (zBias 256 (20 * 25)) := by
  cega

/-- The group row of even group `8` (modes `224`, …, `247`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit8 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 224 24) (zBias 256 (20 * 24))))

/-- The stored even group `8` (kind `meridional`, degree `18`, modes `224 ≤ k < 248`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 24)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit8_eq :
    (evenPsiCwLit8 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 224 24) (zBias 256 (20 * 24)) := by
  cega

/-- The group row of even group `9` (modes `248`, …, `270`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit9 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 248 23) (zBias 256 (20 * 23))))

/-- The stored even group `9` (kind `meridional`, degree `20`, modes `248 ≤ k < 271`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 23)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit9_eq :
    (evenPsiCwLit9 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 248 23) (zBias 256 (20 * 23)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
