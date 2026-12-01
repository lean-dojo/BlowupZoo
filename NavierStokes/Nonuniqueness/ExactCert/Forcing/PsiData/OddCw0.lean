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
# Group rows of the odd November eigenvectors, part 0

## Motivation

Level 8's kernel of the rows of the fields reads, for every group of ball modes of one kind and
degree, one packed row of the coefficients of the fields on the modes of the group. Which rows are
they for the odd eigenvectors of `eig.mat` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 6.3,
pp. 63-64)?

## The idea

The row of a group is level 8's `groupCwRow` of the coefficients `rowCw oddRadialMode oddPsiNum`:
the numerator of the signed coordinate on the grid `2⁻⁹⁶` times the weight of the mode on the grid
`2⁻⁶⁴`, `25` fields at the field stride `25`. Each row is computed when the module is elaborated
and stored with a bias as one natural number, and the kernel checks that the stored number is the
row.

## Main results

All for one example, the odd eigenvectors of the November data.

* `oddPsiCwLit0` to `oddPsiCwLit8` with their equations `oddPsiCwLit0_eq` to `oddPsiCwLit8_eq`:
  the rows of the odd groups `0` to `8`.

## Relations

`rowCw` is of `Exact/Forcing/RowPrograms.lean`, `oddPsiNum` of
`Exact/Forcing/NovemberNumerators.lean`, `groupCwRow` and `wfixOf` are level 8's
(`Ball/QGram/SectorData.lean`). Level 8's rows for its own eigenvectors are in
`Ball/QGram/GroupData/`. `Sectors.lean` of this folder collects the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-psi-data.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The group row of odd group `0` (modes `0`, …, `31`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit0 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 0 32) (zBias 256 (25 * 32))))

/-- The stored odd group `0` (kind `meridional`, degree `1`, modes `0 ≤ k < 32`), cast to `ℤ`, is
its `groupCwRow` plus `zBias 256 (25 * 32)`: `25` fields at the field stride `25`, the modes in
reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit0_eq :
    (oddPsiCwLit0 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 0 32) (zBias 256 (25 * 32)) := by
  cega

/-- The group row of odd group `1` (modes `32`, …, `62`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit1 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 32 31) (zBias 256 (25 * 31))))

/-- The stored odd group `1` (kind `meridional`, degree `3`, modes `32 ≤ k < 63`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 31)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit1_eq :
    (oddPsiCwLit1 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 32 31) (zBias 256 (25 * 31)) := by
  cega

/-- The group row of odd group `2` (modes `63`, …, `92`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit2 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 63 30) (zBias 256 (25 * 30))))

/-- The stored odd group `2` (kind `meridional`, degree `5`, modes `63 ≤ k < 93`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 30)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit2_eq :
    (oddPsiCwLit2 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 63 30) (zBias 256 (25 * 30)) := by
  cega

/-- The group row of odd group `3` (modes `93`, …, `121`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit3 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 93 29) (zBias 256 (25 * 29))))

/-- The stored odd group `3` (kind `meridional`, degree `7`, modes `93 ≤ k < 122`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 29)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit3_eq :
    (oddPsiCwLit3 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 93 29) (zBias 256 (25 * 29)) := by
  cega

/-- The group row of odd group `4` (modes `122`, …, `149`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit4 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 122 28) (zBias 256 (25 * 28))))

/-- The stored odd group `4` (kind `meridional`, degree `9`, modes `122 ≤ k < 150`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 28)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit4_eq :
    (oddPsiCwLit4 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 122 28) (zBias 256 (25 * 28)) := by
  cega

/-- The group row of odd group `5` (modes `150`, …, `176`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit5 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 150 27) (zBias 256 (25 * 27))))

/-- The stored odd group `5` (kind `meridional`, degree `11`, modes `150 ≤ k < 177`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 27)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit5_eq :
    (oddPsiCwLit5 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 150 27) (zBias 256 (25 * 27)) := by
  cega

/-- The group row of odd group `6` (modes `177`, …, `202`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit6 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 177 26) (zBias 256 (25 * 26))))

/-- The stored odd group `6` (kind `meridional`, degree `13`, modes `177 ≤ k < 203`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 26)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit6_eq :
    (oddPsiCwLit6 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 177 26) (zBias 256 (25 * 26)) := by
  cega

/-- The group row of odd group `7` (modes `203`, …, `227`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit7 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 203 25) (zBias 256 (25 * 25))))

/-- The stored odd group `7` (kind `meridional`, degree `15`, modes `203 ≤ k < 228`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 25)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit7_eq :
    (oddPsiCwLit7 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 203 25) (zBias 256 (25 * 25)) := by
  cega

/-- The group row of odd group `8` (modes `228`, …, `251`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit8 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 228 24) (zBias 256 (25 * 24))))

/-- The stored odd group `8` (kind `meridional`, degree `17`, modes `228 ≤ k < 252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 24)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit8_eq :
    (oddPsiCwLit8 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 228 24) (zBias 256 (25 * 24)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
