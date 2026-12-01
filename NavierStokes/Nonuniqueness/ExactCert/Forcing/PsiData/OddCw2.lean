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
# Group rows of the odd November eigenvectors, part 2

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

* `oddPsiCwLit23` to `oddPsiCwLit51` with their equations `oddPsiCwLit23_eq` to
  `oddPsiCwLit51_eq`: the rows of the odd groups `23` to `51`.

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

/-- The group row of odd group `23` (modes `506`, …, `517`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit23 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 506 12) (zBias 256 (25 * 12))))

/-- The stored odd group `23` (kind `meridional`, degree `47`, modes `506 ≤ k < 518`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit23_eq :
    (oddPsiCwLit23 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 506 12) (zBias 256 (25 * 12)) := by
  cega

/-- The group row of odd group `24` (modes `518`, …, `529`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit24 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 518 12) (zBias 256 (25 * 12))))

/-- The stored odd group `24` (kind `meridional`, degree `49`, modes `518 ≤ k < 530`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit24_eq :
    (oddPsiCwLit24 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 518 12) (zBias 256 (25 * 12)) := by
  cega

/-- The group row of odd group `25` (modes `530`, …, `540`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit25 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 530 11) (zBias 256 (25 * 11))))

/-- The stored odd group `25` (kind `meridional`, degree `51`, modes `530 ≤ k < 541`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 11)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit25_eq :
    (oddPsiCwLit25 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 530 11) (zBias 256 (25 * 11)) := by
  cega

/-- The group row of odd group `26` (modes `541`, …, `550`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit26 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 541 10) (zBias 256 (25 * 10))))

/-- The stored odd group `26` (kind `meridional`, degree `53`, modes `541 ≤ k < 551`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit26_eq :
    (oddPsiCwLit26 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 541 10) (zBias 256 (25 * 10)) := by
  cega

/-- The group row of odd group `27` (modes `551`, …, `560`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit27 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 551 10) (zBias 256 (25 * 10))))

/-- The stored odd group `27` (kind `meridional`, degree `55`, modes `551 ≤ k < 561`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit27_eq :
    (oddPsiCwLit27 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 551 10) (zBias 256 (25 * 10)) := by
  cega

/-- The group row of odd group `28` (modes `561`, …, `569`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit28 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 561 9) (zBias 256 (25 * 9))))

/-- The stored odd group `28` (kind `meridional`, degree `57`, modes `561 ≤ k < 570`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit28_eq :
    (oddPsiCwLit28 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 561 9) (zBias 256 (25 * 9)) := by
  cega

/-- The group row of odd group `29` (modes `570`, …, `578`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit29 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 570 9) (zBias 256 (25 * 9))))

/-- The stored odd group `29` (kind `meridional`, degree `59`, modes `570 ≤ k < 579`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit29_eq :
    (oddPsiCwLit29 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 570 9) (zBias 256 (25 * 9)) := by
  cega

/-- The group row of odd group `30` (modes `579`, …, `586`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit30 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 579 8) (zBias 256 (25 * 8))))

/-- The stored odd group `30` (kind `meridional`, degree `61`, modes `579 ≤ k < 587`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit30_eq :
    (oddPsiCwLit30 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 579 8) (zBias 256 (25 * 8)) := by
  cega

/-- The group row of odd group `31` (modes `587`, …, `593`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit31 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 587 7) (zBias 256 (25 * 7))))

/-- The stored odd group `31` (kind `meridional`, degree `63`, modes `587 ≤ k < 594`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit31_eq :
    (oddPsiCwLit31 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 587 7) (zBias 256 (25 * 7)) := by
  cega

/-- The group row of odd group `32` (modes `594`, …, `600`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit32 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 594 7) (zBias 256 (25 * 7))))

/-- The stored odd group `32` (kind `meridional`, degree `65`, modes `594 ≤ k < 601`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit32_eq :
    (oddPsiCwLit32 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 594 7) (zBias 256 (25 * 7)) := by
  cega

/-- The group row of odd group `33` (modes `601`, …, `606`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit33 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 601 6) (zBias 256 (25 * 6))))

/-- The stored odd group `33` (kind `meridional`, degree `67`, modes `601 ≤ k < 607`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit33_eq :
    (oddPsiCwLit33 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 601 6) (zBias 256 (25 * 6)) := by
  cega

/-- The group row of odd group `34` (modes `607`, …, `612`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit34 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 607 6) (zBias 256 (25 * 6))))

/-- The stored odd group `34` (kind `meridional`, degree `69`, modes `607 ≤ k < 613`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit34_eq :
    (oddPsiCwLit34 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 607 6) (zBias 256 (25 * 6)) := by
  cega

/-- The group row of odd group `35` (modes `613`, …, `617`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit35 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 613 5) (zBias 256 (25 * 5))))

/-- The stored odd group `35` (kind `meridional`, degree `71`, modes `613 ≤ k < 618`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit35_eq :
    (oddPsiCwLit35 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 613 5) (zBias 256 (25 * 5)) := by
  cega

/-- The group row of odd group `36` (modes `618`, …, `622`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit36 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 618 5) (zBias 256 (25 * 5))))

/-- The stored odd group `36` (kind `meridional`, degree `73`, modes `618 ≤ k < 623`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit36_eq :
    (oddPsiCwLit36 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 618 5) (zBias 256 (25 * 5)) := by
  cega

/-- The group row of odd group `37` (modes `623`, …, `626`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit37 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 623 4) (zBias 256 (25 * 4))))

/-- The stored odd group `37` (kind `meridional`, degree `75`, modes `623 ≤ k < 627`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit37_eq :
    (oddPsiCwLit37 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 623 4) (zBias 256 (25 * 4)) := by
  cega

/-- The group row of odd group `38` (modes `627`, …, `630`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit38 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 627 4) (zBias 256 (25 * 4))))

/-- The stored odd group `38` (kind `meridional`, degree `77`, modes `627 ≤ k < 631`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit38_eq :
    (oddPsiCwLit38 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 627 4) (zBias 256 (25 * 4)) := by
  cega

/-- The group row of odd group `39` (modes `631`, …, `633`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit39 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 631 3) (zBias 256 (25 * 3))))

/-- The stored odd group `39` (kind `meridional`, degree `79`, modes `631 ≤ k < 634`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit39_eq :
    (oddPsiCwLit39 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 631 3) (zBias 256 (25 * 3)) := by
  cega

/-- The group row of odd group `40` (modes `634`, …, `636`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit40 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 634 3) (zBias 256 (25 * 3))))

/-- The stored odd group `40` (kind `meridional`, degree `81`, modes `634 ≤ k < 637`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit40_eq :
    (oddPsiCwLit40 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 634 3) (zBias 256 (25 * 3)) := by
  cega

/-- The group row of odd group `41` (modes `637`, …, `638`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit41 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 637 2) (zBias 256 (25 * 2))))

/-- The stored odd group `41` (kind `meridional`, degree `83`, modes `637 ≤ k < 639`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit41_eq :
    (oddPsiCwLit41 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 637 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `42` (modes `639`, …, `640`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit42 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 639 2) (zBias 256 (25 * 2))))

/-- The stored odd group `42` (kind `meridional`, degree `85`, modes `639 ≤ k < 641`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit42_eq :
    (oddPsiCwLit42 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 639 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `43` (modes `641`, …, `642`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit43 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 641 2) (zBias 256 (25 * 2))))

/-- The stored odd group `43` (kind `meridional`, degree `87`, modes `641 ≤ k < 643`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit43_eq :
    (oddPsiCwLit43 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 641 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `44` (modes `643`, …, `643`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit44 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 643 1) (zBias 256 (25 * 1))))

/-- The stored odd group `44` (kind `meridional`, degree `89`, modes `643 ≤ k < 644`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit44_eq :
    (oddPsiCwLit44 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 643 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `45` (modes `644`, …, `644`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit45 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 644 1) (zBias 256 (25 * 1))))

/-- The stored odd group `45` (kind `meridional`, degree `91`, modes `644 ≤ k < 645`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit45_eq :
    (oddPsiCwLit45 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 644 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `46` (modes `645`, …, `645`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit46 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 645 1) (zBias 256 (25 * 1))))

/-- The stored odd group `46` (kind `meridional`, degree `93`, modes `645 ≤ k < 646`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit46_eq :
    (oddPsiCwLit46 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 645 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `47` (modes `646`, …, `646`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit47 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 646 1) (zBias 256 (25 * 1))))

/-- The stored odd group `47` (kind `meridional`, degree `95`, modes `646 ≤ k < 647`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit47_eq :
    (oddPsiCwLit47 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 646 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `48` (modes `647`, …, `677`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit48 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 647 31) (zBias 256 (25 * 31))))

/-- The stored odd group `48` (kind `azimuthal`, degree `2`, modes `647 ≤ k < 678`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 31)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit48_eq :
    (oddPsiCwLit48 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 647 31) (zBias 256 (25 * 31)) := by
  cega

/-- The group row of odd group `49` (modes `678`, …, `707`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit49 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 678 30) (zBias 256 (25 * 30))))

/-- The stored odd group `49` (kind `azimuthal`, degree `4`, modes `678 ≤ k < 708`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 30)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit49_eq :
    (oddPsiCwLit49 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 678 30) (zBias 256 (25 * 30)) := by
  cega

/-- The group row of odd group `50` (modes `708`, …, `736`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit50 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 708 29) (zBias 256 (25 * 29))))

/-- The stored odd group `50` (kind `azimuthal`, degree `6`, modes `708 ≤ k < 737`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 29)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit50_eq :
    (oddPsiCwLit50 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 708 29) (zBias 256 (25 * 29)) := by
  cega

/-- The group row of odd group `51` (modes `737`, …, `764`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit51 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 737 28) (zBias 256 (25 * 28))))

/-- The stored odd group `51` (kind `azimuthal`, degree `8`, modes `737 ≤ k < 765`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (25 * 28)`: `25` fields at the field stride `25`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit51_eq :
    (oddPsiCwLit51 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 737 28) (zBias 256 (25 * 28)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
