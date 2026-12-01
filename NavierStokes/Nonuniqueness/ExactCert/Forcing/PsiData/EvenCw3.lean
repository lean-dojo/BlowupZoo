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
# Group rows of the even November eigenvectors, part 3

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

* `evenPsiCwLit53` to `evenPsiCwLit63` with their equations `evenPsiCwLit53_eq` to
  `evenPsiCwLit63_eq`: the rows of the even groups `53` to `63`.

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

/-- The group row of even group `53` (modes `774`, …, `800`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit53 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 774 27) (zBias 256 (20 * 27))))

/-- The stored even group `53` (kind `azimuthal`, degree `11`, modes `774 ≤ k < 801`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit53_eq :
    (evenPsiCwLit53 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 774 27) (zBias 256 (20 * 27)) := by
  cega

/-- The group row of even group `54` (modes `801`, …, `826`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit54 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 801 26) (zBias 256 (20 * 26))))

/-- The stored even group `54` (kind `azimuthal`, degree `13`, modes `801 ≤ k < 827`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 26)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit54_eq :
    (evenPsiCwLit54 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 801 26) (zBias 256 (20 * 26)) := by
  cega

/-- The group row of even group `55` (modes `827`, …, `851`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit55 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 827 25) (zBias 256 (20 * 25))))

/-- The stored even group `55` (kind `azimuthal`, degree `15`, modes `827 ≤ k < 852`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 25)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit55_eq :
    (evenPsiCwLit55 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 827 25) (zBias 256 (20 * 25)) := by
  cega

/-- The group row of even group `56` (modes `852`, …, `875`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit56 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 852 24) (zBias 256 (20 * 24))))

/-- The stored even group `56` (kind `azimuthal`, degree `17`, modes `852 ≤ k < 876`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 24)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit56_eq :
    (evenPsiCwLit56 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 852 24) (zBias 256 (20 * 24)) := by
  cega

/-- The group row of even group `57` (modes `876`, …, `898`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit57 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 876 23) (zBias 256 (20 * 23))))

/-- The stored even group `57` (kind `azimuthal`, degree `19`, modes `876 ≤ k < 899`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 23)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit57_eq :
    (evenPsiCwLit57 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 876 23) (zBias 256 (20 * 23)) := by
  cega

/-- The group row of even group `58` (modes `899`, …, `920`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit58 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 899 22) (zBias 256 (20 * 22))))

/-- The stored even group `58` (kind `azimuthal`, degree `21`, modes `899 ≤ k < 921`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 22)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit58_eq :
    (evenPsiCwLit58 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 899 22) (zBias 256 (20 * 22)) := by
  cega

/-- The group row of even group `59` (modes `921`, …, `941`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit59 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 921 21) (zBias 256 (20 * 21))))

/-- The stored even group `59` (kind `azimuthal`, degree `23`, modes `921 ≤ k < 942`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 21)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit59_eq :
    (evenPsiCwLit59 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 921 21) (zBias 256 (20 * 21)) := by
  cega

/-- The group row of even group `60` (modes `942`, …, `961`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit60 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 942 20) (zBias 256 (20 * 20))))

/-- The stored even group `60` (kind `azimuthal`, degree `25`, modes `942 ≤ k < 962`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit60_eq :
    (evenPsiCwLit60 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 942 20) (zBias 256 (20 * 20)) := by
  cega

/-- The group row of even group `61` (modes `962`, …, `981`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit61 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 962 20) (zBias 256 (20 * 20))))

/-- The stored even group `61` (kind `azimuthal`, degree `27`, modes `962 ≤ k < 982`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit61_eq :
    (evenPsiCwLit61 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 962 20) (zBias 256 (20 * 20)) := by
  cega

/-- The group row of even group `62` (modes `982`, …, `1000`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit62 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 982 19) (zBias 256 (20 * 19))))

/-- The stored even group `62` (kind `azimuthal`, degree `29`, modes `982 ≤ k < 1001`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 19)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit62_eq :
    (evenPsiCwLit62 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 982 19) (zBias 256 (20 * 19)) := by
  cega

/-- The group row of even group `63` (modes `1001`, …, `1018`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit63 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1001 18) (zBias 256 (20 * 18))))

/-- The stored even group `63` (kind `azimuthal`, degree `31`, modes `1001 ≤ k < 1019`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 18)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit63_eq :
    (evenPsiCwLit63 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1001 18) (zBias 256 (20 * 18)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
