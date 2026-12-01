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
# Group rows of the even November eigenvectors, part 2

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

* `evenPsiCwLit24` to `evenPsiCwLit52` with their equations `evenPsiCwLit24_eq` to
  `evenPsiCwLit52_eq`: the rows of the even groups `24` to `52`.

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

/-- The group row of even group `24` (modes `508`, …, `518`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit24 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 508 11) (zBias 256 (20 * 11))))

/-- The stored even group `24` (kind `meridional`, degree `50`, modes `508 ≤ k < 519`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit24_eq :
    (evenPsiCwLit24 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 508 11) (zBias 256 (20 * 11)) := by
  cega

/-- The group row of even group `25` (modes `519`, …, `529`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit25 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 519 11) (zBias 256 (20 * 11))))

/-- The stored even group `25` (kind `meridional`, degree `52`, modes `519 ≤ k < 530`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit25_eq :
    (evenPsiCwLit25 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 519 11) (zBias 256 (20 * 11)) := by
  cega

/-- The group row of even group `26` (modes `530`, …, `539`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit26 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 530 10) (zBias 256 (20 * 10))))

/-- The stored even group `26` (kind `meridional`, degree `54`, modes `530 ≤ k < 540`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 10)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit26_eq :
    (evenPsiCwLit26 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 530 10) (zBias 256 (20 * 10)) := by
  cega

/-- The group row of even group `27` (modes `540`, …, `548`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit27 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 540 9) (zBias 256 (20 * 9))))

/-- The stored even group `27` (kind `meridional`, degree `56`, modes `540 ≤ k < 549`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit27_eq :
    (evenPsiCwLit27 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 540 9) (zBias 256 (20 * 9)) := by
  cega

/-- The group row of even group `28` (modes `549`, …, `557`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit28 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 549 9) (zBias 256 (20 * 9))))

/-- The stored even group `28` (kind `meridional`, degree `58`, modes `549 ≤ k < 558`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit28_eq :
    (evenPsiCwLit28 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 549 9) (zBias 256 (20 * 9)) := by
  cega

/-- The group row of even group `29` (modes `558`, …, `565`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit29 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 558 8) (zBias 256 (20 * 8))))

/-- The stored even group `29` (kind `meridional`, degree `60`, modes `558 ≤ k < 566`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit29_eq :
    (evenPsiCwLit29 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 558 8) (zBias 256 (20 * 8)) := by
  cega

/-- The group row of even group `30` (modes `566`, …, `573`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit30 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 566 8) (zBias 256 (20 * 8))))

/-- The stored even group `30` (kind `meridional`, degree `62`, modes `566 ≤ k < 574`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit30_eq :
    (evenPsiCwLit30 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 566 8) (zBias 256 (20 * 8)) := by
  cega

/-- The group row of even group `31` (modes `574`, …, `580`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit31 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 574 7) (zBias 256 (20 * 7))))

/-- The stored even group `31` (kind `meridional`, degree `64`, modes `574 ≤ k < 581`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 7)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit31_eq :
    (evenPsiCwLit31 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 574 7) (zBias 256 (20 * 7)) := by
  cega

/-- The group row of even group `32` (modes `581`, …, `586`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit32 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 581 6) (zBias 256 (20 * 6))))

/-- The stored even group `32` (kind `meridional`, degree `66`, modes `581 ≤ k < 587`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit32_eq :
    (evenPsiCwLit32 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 581 6) (zBias 256 (20 * 6)) := by
  cega

/-- The group row of even group `33` (modes `587`, …, `592`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit33 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 587 6) (zBias 256 (20 * 6))))

/-- The stored even group `33` (kind `meridional`, degree `68`, modes `587 ≤ k < 593`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit33_eq :
    (evenPsiCwLit33 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 587 6) (zBias 256 (20 * 6)) := by
  cega

/-- The group row of even group `34` (modes `593`, …, `597`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit34 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 593 5) (zBias 256 (20 * 5))))

/-- The stored even group `34` (kind `meridional`, degree `70`, modes `593 ≤ k < 598`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit34_eq :
    (evenPsiCwLit34 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 593 5) (zBias 256 (20 * 5)) := by
  cega

/-- The group row of even group `35` (modes `598`, …, `602`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit35 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 598 5) (zBias 256 (20 * 5))))

/-- The stored even group `35` (kind `meridional`, degree `72`, modes `598 ≤ k < 603`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit35_eq :
    (evenPsiCwLit35 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 598 5) (zBias 256 (20 * 5)) := by
  cega

/-- The group row of even group `36` (modes `603`, …, `606`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit36 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 603 4) (zBias 256 (20 * 4))))

/-- The stored even group `36` (kind `meridional`, degree `74`, modes `603 ≤ k < 607`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit36_eq :
    (evenPsiCwLit36 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 603 4) (zBias 256 (20 * 4)) := by
  cega

/-- The group row of even group `37` (modes `607`, …, `610`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit37 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 607 4) (zBias 256 (20 * 4))))

/-- The stored even group `37` (kind `meridional`, degree `76`, modes `607 ≤ k < 611`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit37_eq :
    (evenPsiCwLit37 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 607 4) (zBias 256 (20 * 4)) := by
  cega

/-- The group row of even group `38` (modes `611`, …, `613`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit38 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 611 3) (zBias 256 (20 * 3))))

/-- The stored even group `38` (kind `meridional`, degree `78`, modes `611 ≤ k < 614`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit38_eq :
    (evenPsiCwLit38 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 611 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `39` (modes `614`, …, `616`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit39 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 614 3) (zBias 256 (20 * 3))))

/-- The stored even group `39` (kind `meridional`, degree `80`, modes `614 ≤ k < 617`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit39_eq :
    (evenPsiCwLit39 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 614 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `40` (modes `617`, …, `619`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit40 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 617 3) (zBias 256 (20 * 3))))

/-- The stored even group `40` (kind `meridional`, degree `82`, modes `617 ≤ k < 620`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit40_eq :
    (evenPsiCwLit40 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 617 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `41` (modes `620`, …, `621`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit41 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 620 2) (zBias 256 (20 * 2))))

/-- The stored even group `41` (kind `meridional`, degree `84`, modes `620 ≤ k < 622`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit41_eq :
    (evenPsiCwLit41 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 620 2) (zBias 256 (20 * 2)) := by
  cega

/-- The group row of even group `42` (modes `622`, …, `623`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit42 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 622 2) (zBias 256 (20 * 2))))

/-- The stored even group `42` (kind `meridional`, degree `86`, modes `622 ≤ k < 624`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit42_eq :
    (evenPsiCwLit42 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 622 2) (zBias 256 (20 * 2)) := by
  cega

/-- The group row of even group `43` (modes `624`, …, `624`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit43 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 624 1) (zBias 256 (20 * 1))))

/-- The stored even group `43` (kind `meridional`, degree `88`, modes `624 ≤ k < 625`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit43_eq :
    (evenPsiCwLit43 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 624 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `44` (modes `625`, …, `625`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit44 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 625 1) (zBias 256 (20 * 1))))

/-- The stored even group `44` (kind `meridional`, degree `90`, modes `625 ≤ k < 626`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit44_eq :
    (evenPsiCwLit44 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 625 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `45` (modes `626`, …, `626`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit45 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 626 1) (zBias 256 (20 * 1))))

/-- The stored even group `45` (kind `meridional`, degree `92`, modes `626 ≤ k < 627`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit45_eq :
    (evenPsiCwLit45 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 626 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `46` (modes `627`, …, `627`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit46 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 627 1) (zBias 256 (20 * 1))))

/-- The stored even group `46` (kind `meridional`, degree `94`, modes `627 ≤ k < 628`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit46_eq :
    (evenPsiCwLit46 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 627 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `47` (modes `628`, …, `628`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit47 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 628 1) (zBias 256 (20 * 1))))

/-- The stored even group `47` (kind `meridional`, degree `96`, modes `628 ≤ k < 629`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit47_eq :
    (evenPsiCwLit47 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 628 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `48` (modes `629`, …, `659`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit48 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 629 31) (zBias 256 (20 * 31))))

/-- The stored even group `48` (kind `azimuthal`, degree `1`, modes `629 ≤ k < 660`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 31)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit48_eq :
    (evenPsiCwLit48 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 629 31) (zBias 256 (20 * 31)) := by
  cega

/-- The group row of even group `49` (modes `660`, …, `689`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit49 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 660 30) (zBias 256 (20 * 30))))

/-- The stored even group `49` (kind `azimuthal`, degree `3`, modes `660 ≤ k < 690`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 30)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit49_eq :
    (evenPsiCwLit49 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 660 30) (zBias 256 (20 * 30)) := by
  cega

/-- The group row of even group `50` (modes `690`, …, `718`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit50 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 690 29) (zBias 256 (20 * 29))))

/-- The stored even group `50` (kind `azimuthal`, degree `5`, modes `690 ≤ k < 719`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 29)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit50_eq :
    (evenPsiCwLit50 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 690 29) (zBias 256 (20 * 29)) := by
  cega

/-- The group row of even group `51` (modes `719`, …, `746`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit51 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 719 28) (zBias 256 (20 * 28))))

/-- The stored even group `51` (kind `azimuthal`, degree `7`, modes `719 ≤ k < 747`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 28)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit51_eq :
    (evenPsiCwLit51 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 719 28) (zBias 256 (20 * 28)) := by
  cega

/-- The group row of even group `52` (modes `747`, …, `773`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit52 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 747 27) (zBias 256 (20 * 27))))

/-- The stored even group `52` (kind `azimuthal`, degree `9`, modes `747 ≤ k < 774`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit52_eq :
    (evenPsiCwLit52 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 747 27) (zBias 256 (20 * 27)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
