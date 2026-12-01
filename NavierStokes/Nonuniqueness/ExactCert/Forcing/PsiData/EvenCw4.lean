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
# Group rows of the even November eigenvectors, part 4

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

* `evenPsiCwLit64` to `evenPsiCwLit95` with their equations `evenPsiCwLit64_eq` to
  `evenPsiCwLit95_eq`: the rows of the even groups `64` to `95`.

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

/-- The group row of even group `64` (modes `1019`, …, `1035`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit64 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1019 17) (zBias 256 (20 * 17))))

/-- The stored even group `64` (kind `azimuthal`, degree `33`, modes `1019 ≤ k < 1036`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 17)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit64_eq :
    (evenPsiCwLit64 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1019 17) (zBias 256 (20 * 17)) := by
  cega

/-- The group row of even group `65` (modes `1036`, …, `1051`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit65 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1036 16) (zBias 256 (20 * 16))))

/-- The stored even group `65` (kind `azimuthal`, degree `35`, modes `1036 ≤ k < 1052`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit65_eq :
    (evenPsiCwLit65 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1036 16) (zBias 256 (20 * 16)) := by
  cega

/-- The group row of even group `66` (modes `1052`, …, `1067`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit66 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1052 16) (zBias 256 (20 * 16))))

/-- The stored even group `66` (kind `azimuthal`, degree `37`, modes `1052 ≤ k < 1068`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit66_eq :
    (evenPsiCwLit66 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1052 16) (zBias 256 (20 * 16)) := by
  cega

/-- The group row of even group `67` (modes `1068`, …, `1082`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit67 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1068 15) (zBias 256 (20 * 15))))

/-- The stored even group `67` (kind `azimuthal`, degree `39`, modes `1068 ≤ k < 1083`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 15)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit67_eq :
    (evenPsiCwLit67 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1068 15) (zBias 256 (20 * 15)) := by
  cega

/-- The group row of even group `68` (modes `1083`, …, `1096`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit68 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1083 14) (zBias 256 (20 * 14))))

/-- The stored even group `68` (kind `azimuthal`, degree `41`, modes `1083 ≤ k < 1097`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit68_eq :
    (evenPsiCwLit68 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1083 14) (zBias 256 (20 * 14)) := by
  cega

/-- The group row of even group `69` (modes `1097`, …, `1109`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit69 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1097 13) (zBias 256 (20 * 13))))

/-- The stored even group `69` (kind `azimuthal`, degree `43`, modes `1097 ≤ k < 1110`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit69_eq :
    (evenPsiCwLit69 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1097 13) (zBias 256 (20 * 13)) := by
  cega

/-- The group row of even group `70` (modes `1110`, …, `1122`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit70 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1110 13) (zBias 256 (20 * 13))))

/-- The stored even group `70` (kind `azimuthal`, degree `45`, modes `1110 ≤ k < 1123`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit70_eq :
    (evenPsiCwLit70 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1110 13) (zBias 256 (20 * 13)) := by
  cega

/-- The group row of even group `71` (modes `1123`, …, `1134`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit71 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1123 12) (zBias 256 (20 * 12))))

/-- The stored even group `71` (kind `azimuthal`, degree `47`, modes `1123 ≤ k < 1135`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 12)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit71_eq :
    (evenPsiCwLit71 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1123 12) (zBias 256 (20 * 12)) := by
  cega

/-- The group row of even group `72` (modes `1135`, …, `1145`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit72 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1135 11) (zBias 256 (20 * 11))))

/-- The stored even group `72` (kind `azimuthal`, degree `49`, modes `1135 ≤ k < 1146`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit72_eq :
    (evenPsiCwLit72 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1135 11) (zBias 256 (20 * 11)) := by
  cega

/-- The group row of even group `73` (modes `1146`, …, `1156`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit73 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1146 11) (zBias 256 (20 * 11))))

/-- The stored even group `73` (kind `azimuthal`, degree `51`, modes `1146 ≤ k < 1157`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit73_eq :
    (evenPsiCwLit73 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1146 11) (zBias 256 (20 * 11)) := by
  cega

/-- The group row of even group `74` (modes `1157`, …, `1166`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit74 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1157 10) (zBias 256 (20 * 10))))

/-- The stored even group `74` (kind `azimuthal`, degree `53`, modes `1157 ≤ k < 1167`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 10)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit74_eq :
    (evenPsiCwLit74 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1157 10) (zBias 256 (20 * 10)) := by
  cega

/-- The group row of even group `75` (modes `1167`, …, `1175`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit75 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1167 9) (zBias 256 (20 * 9))))

/-- The stored even group `75` (kind `azimuthal`, degree `55`, modes `1167 ≤ k < 1176`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit75_eq :
    (evenPsiCwLit75 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1167 9) (zBias 256 (20 * 9)) := by
  cega

/-- The group row of even group `76` (modes `1176`, …, `1184`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit76 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1176 9) (zBias 256 (20 * 9))))

/-- The stored even group `76` (kind `azimuthal`, degree `57`, modes `1176 ≤ k < 1185`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit76_eq :
    (evenPsiCwLit76 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1176 9) (zBias 256 (20 * 9)) := by
  cega

/-- The group row of even group `77` (modes `1185`, …, `1192`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit77 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1185 8) (zBias 256 (20 * 8))))

/-- The stored even group `77` (kind `azimuthal`, degree `59`, modes `1185 ≤ k < 1193`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit77_eq :
    (evenPsiCwLit77 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1185 8) (zBias 256 (20 * 8)) := by
  cega

/-- The group row of even group `78` (modes `1193`, …, `1200`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit78 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1193 8) (zBias 256 (20 * 8))))

/-- The stored even group `78` (kind `azimuthal`, degree `61`, modes `1193 ≤ k < 1201`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit78_eq :
    (evenPsiCwLit78 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1193 8) (zBias 256 (20 * 8)) := by
  cega

/-- The group row of even group `79` (modes `1201`, …, `1207`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit79 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1201 7) (zBias 256 (20 * 7))))

/-- The stored even group `79` (kind `azimuthal`, degree `63`, modes `1201 ≤ k < 1208`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 7)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit79_eq :
    (evenPsiCwLit79 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1201 7) (zBias 256 (20 * 7)) := by
  cega

/-- The group row of even group `80` (modes `1208`, …, `1213`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit80 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1208 6) (zBias 256 (20 * 6))))

/-- The stored even group `80` (kind `azimuthal`, degree `65`, modes `1208 ≤ k < 1214`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit80_eq :
    (evenPsiCwLit80 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1208 6) (zBias 256 (20 * 6)) := by
  cega

/-- The group row of even group `81` (modes `1214`, …, `1219`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit81 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1214 6) (zBias 256 (20 * 6))))

/-- The stored even group `81` (kind `azimuthal`, degree `67`, modes `1214 ≤ k < 1220`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit81_eq :
    (evenPsiCwLit81 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1214 6) (zBias 256 (20 * 6)) := by
  cega

/-- The group row of even group `82` (modes `1220`, …, `1224`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit82 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1220 5) (zBias 256 (20 * 5))))

/-- The stored even group `82` (kind `azimuthal`, degree `69`, modes `1220 ≤ k < 1225`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit82_eq :
    (evenPsiCwLit82 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1220 5) (zBias 256 (20 * 5)) := by
  cega

/-- The group row of even group `83` (modes `1225`, …, `1229`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit83 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1225 5) (zBias 256 (20 * 5))))

/-- The stored even group `83` (kind `azimuthal`, degree `71`, modes `1225 ≤ k < 1230`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit83_eq :
    (evenPsiCwLit83 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1225 5) (zBias 256 (20 * 5)) := by
  cega

/-- The group row of even group `84` (modes `1230`, …, `1233`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit84 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1230 4) (zBias 256 (20 * 4))))

/-- The stored even group `84` (kind `azimuthal`, degree `73`, modes `1230 ≤ k < 1234`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit84_eq :
    (evenPsiCwLit84 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1230 4) (zBias 256 (20 * 4)) := by
  cega

/-- The group row of even group `85` (modes `1234`, …, `1237`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit85 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1234 4) (zBias 256 (20 * 4))))

/-- The stored even group `85` (kind `azimuthal`, degree `75`, modes `1234 ≤ k < 1238`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit85_eq :
    (evenPsiCwLit85 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1234 4) (zBias 256 (20 * 4)) := by
  cega

/-- The group row of even group `86` (modes `1238`, …, `1240`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit86 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1238 3) (zBias 256 (20 * 3))))

/-- The stored even group `86` (kind `azimuthal`, degree `77`, modes `1238 ≤ k < 1241`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit86_eq :
    (evenPsiCwLit86 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1238 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `87` (modes `1241`, …, `1243`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit87 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1241 3) (zBias 256 (20 * 3))))

/-- The stored even group `87` (kind `azimuthal`, degree `79`, modes `1241 ≤ k < 1244`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit87_eq :
    (evenPsiCwLit87 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1241 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `88` (modes `1244`, …, `1246`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit88 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1244 3) (zBias 256 (20 * 3))))

/-- The stored even group `88` (kind `azimuthal`, degree `81`, modes `1244 ≤ k < 1247`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit88_eq :
    (evenPsiCwLit88 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1244 3) (zBias 256 (20 * 3)) := by
  cega

/-- The group row of even group `89` (modes `1247`, …, `1248`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit89 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1247 2) (zBias 256 (20 * 2))))

/-- The stored even group `89` (kind `azimuthal`, degree `83`, modes `1247 ≤ k < 1249`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit89_eq :
    (evenPsiCwLit89 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1247 2) (zBias 256 (20 * 2)) := by
  cega

/-- The group row of even group `90` (modes `1249`, …, `1250`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit90 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1249 2) (zBias 256 (20 * 2))))

/-- The stored even group `90` (kind `azimuthal`, degree `85`, modes `1249 ≤ k < 1251`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit90_eq :
    (evenPsiCwLit90 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1249 2) (zBias 256 (20 * 2)) := by
  cega

/-- The group row of even group `91` (modes `1251`, …, `1252`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit91 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1251 2) (zBias 256 (20 * 2))))

/-- The stored even group `91` (kind `azimuthal`, degree `87`, modes `1251 ≤ k < 1253`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit91_eq :
    (evenPsiCwLit91 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1251 2) (zBias 256 (20 * 2)) := by
  cega

/-- The group row of even group `92` (modes `1253`, …, `1253`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit92 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1253 1) (zBias 256 (20 * 1))))

/-- The stored even group `92` (kind `azimuthal`, degree `89`, modes `1253 ≤ k < 1254`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit92_eq :
    (evenPsiCwLit92 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1253 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `93` (modes `1254`, …, `1254`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit93 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1254 1) (zBias 256 (20 * 1))))

/-- The stored even group `93` (kind `azimuthal`, degree `91`, modes `1254 ≤ k < 1255`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit93_eq :
    (evenPsiCwLit93 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1254 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `94` (modes `1255`, …, `1255`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit94 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1255 1) (zBias 256 (20 * 1))))

/-- The stored even group `94` (kind `azimuthal`, degree `93`, modes `1255 ≤ k < 1256`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit94_eq :
    (evenPsiCwLit94 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1255 1) (zBias 256 (20 * 1)) := by
  cega

/-- The group row of even group `95` (modes `1256`, …, `1256`) of the November eigenvectors, plus
the bias. -/
def evenPsiCwLit95 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1256 1) (zBias 256 (20 * 1))))

/-- The stored even group `95` (kind `azimuthal`, degree `95`, modes `1256 ≤ k < 1257`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`: `18` fields at the field stride `20`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem evenPsiCwLit95_eq :
    (evenPsiCwLit95 : ℤ) = Int.add
      (groupCwRow (rowCw evenRadialMode evenPsiNum) 20 18 1256 1) (zBias 256 (20 * 1)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
