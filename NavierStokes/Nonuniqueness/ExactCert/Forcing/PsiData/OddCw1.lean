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
# Group rows of the odd November eigenvectors, part 1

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

* `oddPsiCwLit9` to `oddPsiCwLit22` with their equations `oddPsiCwLit9_eq` to `oddPsiCwLit22_eq`:
  the rows of the odd groups `9` to `22`.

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

/-- The group row of odd group `9` (modes `252`, …, `274`) of the November eigenvectors, plus the
bias. -/
def oddPsiCwLit9 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 252 23) (zBias 256 (25 * 23))))

/-- The stored odd group `9` (kind `meridional`, degree `19`, modes `252 ≤ k < 275`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit9_eq :
    (oddPsiCwLit9 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 252 23) (zBias 256 (25 * 23)) := by
  cega

/-- The group row of odd group `10` (modes `275`, …, `297`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit10 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 275 23) (zBias 256 (25 * 23))))

/-- The stored odd group `10` (kind `meridional`, degree `21`, modes `275 ≤ k < 298`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit10_eq :
    (oddPsiCwLit10 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 275 23) (zBias 256 (25 * 23)) := by
  cega

/-- The group row of odd group `11` (modes `298`, …, `319`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit11 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 298 22) (zBias 256 (25 * 22))))

/-- The stored odd group `11` (kind `meridional`, degree `23`, modes `298 ≤ k < 320`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 22)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit11_eq :
    (oddPsiCwLit11 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 298 22) (zBias 256 (25 * 22)) := by
  cega

/-- The group row of odd group `12` (modes `320`, …, `340`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit12 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 320 21) (zBias 256 (25 * 21))))

/-- The stored odd group `12` (kind `meridional`, degree `25`, modes `320 ≤ k < 341`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 21)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit12_eq :
    (oddPsiCwLit12 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 320 21) (zBias 256 (25 * 21)) := by
  cega

/-- The group row of odd group `13` (modes `341`, …, `360`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit13 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 341 20) (zBias 256 (25 * 20))))

/-- The stored odd group `13` (kind `meridional`, degree `27`, modes `341 ≤ k < 361`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 20)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit13_eq :
    (oddPsiCwLit13 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 341 20) (zBias 256 (25 * 20)) := by
  cega

/-- The group row of odd group `14` (modes `361`, …, `379`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit14 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 361 19) (zBias 256 (25 * 19))))

/-- The stored odd group `14` (kind `meridional`, degree `29`, modes `361 ≤ k < 380`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 19)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit14_eq :
    (oddPsiCwLit14 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 361 19) (zBias 256 (25 * 19)) := by
  cega

/-- The group row of odd group `15` (modes `380`, …, `397`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit15 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 380 18) (zBias 256 (25 * 18))))

/-- The stored odd group `15` (kind `meridional`, degree `31`, modes `380 ≤ k < 398`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit15_eq :
    (oddPsiCwLit15 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 380 18) (zBias 256 (25 * 18)) := by
  cega

/-- The group row of odd group `16` (modes `398`, …, `415`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit16 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 398 18) (zBias 256 (25 * 18))))

/-- The stored odd group `16` (kind `meridional`, degree `33`, modes `398 ≤ k < 416`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit16_eq :
    (oddPsiCwLit16 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 398 18) (zBias 256 (25 * 18)) := by
  cega

/-- The group row of odd group `17` (modes `416`, …, `432`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit17 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 416 17) (zBias 256 (25 * 17))))

/-- The stored odd group `17` (kind `meridional`, degree `35`, modes `416 ≤ k < 433`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 17)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit17_eq :
    (oddPsiCwLit17 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 416 17) (zBias 256 (25 * 17)) := by
  cega

/-- The group row of odd group `18` (modes `433`, …, `448`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit18 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 433 16) (zBias 256 (25 * 16))))

/-- The stored odd group `18` (kind `meridional`, degree `37`, modes `433 ≤ k < 449`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 16)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit18_eq :
    (oddPsiCwLit18 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 433 16) (zBias 256 (25 * 16)) := by
  cega

/-- The group row of odd group `19` (modes `449`, …, `463`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit19 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 449 15) (zBias 256 (25 * 15))))

/-- The stored odd group `19` (kind `meridional`, degree `39`, modes `449 ≤ k < 464`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit19_eq :
    (oddPsiCwLit19 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 449 15) (zBias 256 (25 * 15)) := by
  cega

/-- The group row of odd group `20` (modes `464`, …, `478`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit20 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 464 15) (zBias 256 (25 * 15))))

/-- The stored odd group `20` (kind `meridional`, degree `41`, modes `464 ≤ k < 479`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit20_eq :
    (oddPsiCwLit20 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 464 15) (zBias 256 (25 * 15)) := by
  cega

/-- The group row of odd group `21` (modes `479`, …, `492`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit21 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 479 14) (zBias 256 (25 * 14))))

/-- The stored odd group `21` (kind `meridional`, degree `43`, modes `479 ≤ k < 493`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit21_eq :
    (oddPsiCwLit21 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 479 14) (zBias 256 (25 * 14)) := by
  cega

/-- The group row of odd group `22` (modes `493`, …, `505`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit22 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 493 13) (zBias 256 (25 * 13))))

/-- The stored odd group `22` (kind `meridional`, degree `45`, modes `493 ≤ k < 506`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 13)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit22_eq :
    (oddPsiCwLit22 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 493 13) (zBias 256 (25 * 13)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
