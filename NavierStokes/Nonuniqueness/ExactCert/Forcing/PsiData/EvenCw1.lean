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
# Group rows of the even November eigenvectors, part 1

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

* `evenPsiCwLit10` to `evenPsiCwLit23` with their equations `evenPsiCwLit10_eq` to
  `evenPsiCwLit23_eq`: the rows of the even groups `10` to `23`.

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

/-- The group row of even group `10` (modes `271`, …, `292`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit10 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 271 22) (zBias 256 (20 * 22))))

/-- The stored even group `10` (kind `meridional`, degree `22`, modes `271 ≤ k < 293`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 22)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit10_eq :
    (evenPsiCwLit10 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 271 22) (zBias 256 (20 * 22)) := by
  cega

/-- The group row of even group `11` (modes `293`, …, `313`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit11 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 293 21) (zBias 256 (20 * 21))))

/-- The stored even group `11` (kind `meridional`, degree `24`, modes `293 ≤ k < 314`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 21)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit11_eq :
    (evenPsiCwLit11 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 293 21) (zBias 256 (20 * 21)) := by
  cega

/-- The group row of even group `12` (modes `314`, …, `333`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit12 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 314 20) (zBias 256 (20 * 20))))

/-- The stored even group `12` (kind `meridional`, degree `26`, modes `314 ≤ k < 334`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit12_eq :
    (evenPsiCwLit12 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 314 20) (zBias 256 (20 * 20)) := by
  cega

/-- The group row of even group `13` (modes `334`, …, `353`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit13 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 334 20) (zBias 256 (20 * 20))))

/-- The stored even group `13` (kind `meridional`, degree `28`, modes `334 ≤ k < 354`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit13_eq :
    (evenPsiCwLit13 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 334 20) (zBias 256 (20 * 20)) := by
  cega

/-- The group row of even group `14` (modes `354`, …, `372`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit14 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 354 19) (zBias 256 (20 * 19))))

/-- The stored even group `14` (kind `meridional`, degree `30`, modes `354 ≤ k < 373`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 19)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit14_eq :
    (evenPsiCwLit14 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 354 19) (zBias 256 (20 * 19)) := by
  cega

/-- The group row of even group `15` (modes `373`, …, `390`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit15 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 373 18) (zBias 256 (20 * 18))))

/-- The stored even group `15` (kind `meridional`, degree `32`, modes `373 ≤ k < 391`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 18)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit15_eq :
    (evenPsiCwLit15 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 373 18) (zBias 256 (20 * 18)) := by
  cega

/-- The group row of even group `16` (modes `391`, …, `407`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit16 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 391 17) (zBias 256 (20 * 17))))

/-- The stored even group `16` (kind `meridional`, degree `34`, modes `391 ≤ k < 408`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 17)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit16_eq :
    (evenPsiCwLit16 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 391 17) (zBias 256 (20 * 17)) := by
  cega

/-- The group row of even group `17` (modes `408`, …, `423`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit17 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 408 16) (zBias 256 (20 * 16))))

/-- The stored even group `17` (kind `meridional`, degree `36`, modes `408 ≤ k < 424`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit17_eq :
    (evenPsiCwLit17 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 408 16) (zBias 256 (20 * 16)) := by
  cega

/-- The group row of even group `18` (modes `424`, …, `439`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit18 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 424 16) (zBias 256 (20 * 16))))

/-- The stored even group `18` (kind `meridional`, degree `38`, modes `424 ≤ k < 440`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit18_eq :
    (evenPsiCwLit18 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 424 16) (zBias 256 (20 * 16)) := by
  cega

/-- The group row of even group `19` (modes `440`, …, `454`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit19 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 440 15) (zBias 256 (20 * 15))))

/-- The stored even group `19` (kind `meridional`, degree `40`, modes `440 ≤ k < 455`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 15)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit19_eq :
    (evenPsiCwLit19 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 440 15) (zBias 256 (20 * 15)) := by
  cega

/-- The group row of even group `20` (modes `455`, …, `468`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit20 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 455 14) (zBias 256 (20 * 14))))

/-- The stored even group `20` (kind `meridional`, degree `42`, modes `455 ≤ k < 469`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit20_eq :
    (evenPsiCwLit20 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 455 14) (zBias 256 (20 * 14)) := by
  cega

/-- The group row of even group `21` (modes `469`, …, `482`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit21 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 469 14) (zBias 256 (20 * 14))))

/-- The stored even group `21` (kind `meridional`, degree `44`, modes `469 ≤ k < 483`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit21_eq :
    (evenPsiCwLit21 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 469 14) (zBias 256 (20 * 14)) := by
  cega

/-- The group row of even group `22` (modes `483`, …, `495`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit22 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 483 13) (zBias 256 (20 * 13))))

/-- The stored even group `22` (kind `meridional`, degree `46`, modes `483 ≤ k < 496`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit22_eq :
    (evenPsiCwLit22 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 483 13) (zBias 256 (20 * 13)) := by
  cega

/-- The group row of even group `23` (modes `496`, …, `507`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit23 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 496 12) (zBias 256 (20 * 12))))

/-- The stored even group `23` (kind `meridional`, degree `48`, modes `496 ≤ k < 508`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 12)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit23_eq :
    (evenPsiCwLit23 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 496 12) (zBias 256 (20 * 12)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
