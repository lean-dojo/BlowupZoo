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
# Group rows of the odd November eigenvectors, part 4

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

* `oddPsiCwLit63` to `oddPsiCwLit94` with their equations `oddPsiCwLit63_eq` to
  `oddPsiCwLit94_eq`: the rows of the odd groups `63` to `94`.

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

/-- The group row of odd group `63` (modes `1013`, …, `1030`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit63 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1013 18) (zBias 256 (25 * 18))))

/-- The stored odd group `63` (kind `azimuthal`, degree `32`, modes `1013 ≤ k < 1031`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit63_eq :
    (oddPsiCwLit63 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1013 18) (zBias 256 (25 * 18)) := by
  cega

/-- The group row of odd group `64` (modes `1031`, …, `1047`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit64 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1031 17) (zBias 256 (25 * 17))))

/-- The stored odd group `64` (kind `azimuthal`, degree `34`, modes `1031 ≤ k < 1048`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 17)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit64_eq :
    (oddPsiCwLit64 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1031 17) (zBias 256 (25 * 17)) := by
  cega

/-- The group row of odd group `65` (modes `1048`, …, `1063`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit65 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1048 16) (zBias 256 (25 * 16))))

/-- The stored odd group `65` (kind `azimuthal`, degree `36`, modes `1048 ≤ k < 1064`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 16)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit65_eq :
    (oddPsiCwLit65 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1048 16) (zBias 256 (25 * 16)) := by
  cega

/-- The group row of odd group `66` (modes `1064`, …, `1078`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit66 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1064 15) (zBias 256 (25 * 15))))

/-- The stored odd group `66` (kind `azimuthal`, degree `38`, modes `1064 ≤ k < 1079`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit66_eq :
    (oddPsiCwLit66 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1064 15) (zBias 256 (25 * 15)) := by
  cega

/-- The group row of odd group `67` (modes `1079`, …, `1092`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit67 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1079 14) (zBias 256 (25 * 14))))

/-- The stored odd group `67` (kind `azimuthal`, degree `40`, modes `1079 ≤ k < 1093`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit67_eq :
    (oddPsiCwLit67 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1079 14) (zBias 256 (25 * 14)) := by
  cega

/-- The group row of odd group `68` (modes `1093`, …, `1106`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit68 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1093 14) (zBias 256 (25 * 14))))

/-- The stored odd group `68` (kind `azimuthal`, degree `42`, modes `1093 ≤ k < 1107`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit68_eq :
    (oddPsiCwLit68 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1093 14) (zBias 256 (25 * 14)) := by
  cega

/-- The group row of odd group `69` (modes `1107`, …, `1119`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit69 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1107 13) (zBias 256 (25 * 13))))

/-- The stored odd group `69` (kind `azimuthal`, degree `44`, modes `1107 ≤ k < 1120`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 13)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit69_eq :
    (oddPsiCwLit69 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1107 13) (zBias 256 (25 * 13)) := by
  cega

/-- The group row of odd group `70` (modes `1120`, …, `1131`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit70 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1120 12) (zBias 256 (25 * 12))))

/-- The stored odd group `70` (kind `azimuthal`, degree `46`, modes `1120 ≤ k < 1132`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit70_eq :
    (oddPsiCwLit70 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1120 12) (zBias 256 (25 * 12)) := by
  cega

/-- The group row of odd group `71` (modes `1132`, …, `1143`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit71 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1132 12) (zBias 256 (25 * 12))))

/-- The stored odd group `71` (kind `azimuthal`, degree `48`, modes `1132 ≤ k < 1144`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit71_eq :
    (oddPsiCwLit71 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1132 12) (zBias 256 (25 * 12)) := by
  cega

/-- The group row of odd group `72` (modes `1144`, …, `1154`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit72 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1144 11) (zBias 256 (25 * 11))))

/-- The stored odd group `72` (kind `azimuthal`, degree `50`, modes `1144 ≤ k < 1155`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 11)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit72_eq :
    (oddPsiCwLit72 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1144 11) (zBias 256 (25 * 11)) := by
  cega

/-- The group row of odd group `73` (modes `1155`, …, `1164`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit73 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1155 10) (zBias 256 (25 * 10))))

/-- The stored odd group `73` (kind `azimuthal`, degree `52`, modes `1155 ≤ k < 1165`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit73_eq :
    (oddPsiCwLit73 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1155 10) (zBias 256 (25 * 10)) := by
  cega

/-- The group row of odd group `74` (modes `1165`, …, `1174`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit74 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1165 10) (zBias 256 (25 * 10))))

/-- The stored odd group `74` (kind `azimuthal`, degree `54`, modes `1165 ≤ k < 1175`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit74_eq :
    (oddPsiCwLit74 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1165 10) (zBias 256 (25 * 10)) := by
  cega

/-- The group row of odd group `75` (modes `1175`, …, `1183`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit75 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1175 9) (zBias 256 (25 * 9))))

/-- The stored odd group `75` (kind `azimuthal`, degree `56`, modes `1175 ≤ k < 1184`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit75_eq :
    (oddPsiCwLit75 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1175 9) (zBias 256 (25 * 9)) := by
  cega

/-- The group row of odd group `76` (modes `1184`, …, `1191`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit76 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1184 8) (zBias 256 (25 * 8))))

/-- The stored odd group `76` (kind `azimuthal`, degree `58`, modes `1184 ≤ k < 1192`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit76_eq :
    (oddPsiCwLit76 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1184 8) (zBias 256 (25 * 8)) := by
  cega

/-- The group row of odd group `77` (modes `1192`, …, `1199`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit77 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1192 8) (zBias 256 (25 * 8))))

/-- The stored odd group `77` (kind `azimuthal`, degree `60`, modes `1192 ≤ k < 1200`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit77_eq :
    (oddPsiCwLit77 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1192 8) (zBias 256 (25 * 8)) := by
  cega

/-- The group row of odd group `78` (modes `1200`, …, `1206`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit78 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1200 7) (zBias 256 (25 * 7))))

/-- The stored odd group `78` (kind `azimuthal`, degree `62`, modes `1200 ≤ k < 1207`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit78_eq :
    (oddPsiCwLit78 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1200 7) (zBias 256 (25 * 7)) := by
  cega

/-- The group row of odd group `79` (modes `1207`, …, `1213`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit79 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1207 7) (zBias 256 (25 * 7))))

/-- The stored odd group `79` (kind `azimuthal`, degree `64`, modes `1207 ≤ k < 1214`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit79_eq :
    (oddPsiCwLit79 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1207 7) (zBias 256 (25 * 7)) := by
  cega

/-- The group row of odd group `80` (modes `1214`, …, `1219`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit80 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1214 6) (zBias 256 (25 * 6))))

/-- The stored odd group `80` (kind `azimuthal`, degree `66`, modes `1214 ≤ k < 1220`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit80_eq :
    (oddPsiCwLit80 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1214 6) (zBias 256 (25 * 6)) := by
  cega

/-- The group row of odd group `81` (modes `1220`, …, `1225`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit81 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1220 6) (zBias 256 (25 * 6))))

/-- The stored odd group `81` (kind `azimuthal`, degree `68`, modes `1220 ≤ k < 1226`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit81_eq :
    (oddPsiCwLit81 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1220 6) (zBias 256 (25 * 6)) := by
  cega

/-- The group row of odd group `82` (modes `1226`, …, `1230`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit82 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1226 5) (zBias 256 (25 * 5))))

/-- The stored odd group `82` (kind `azimuthal`, degree `70`, modes `1226 ≤ k < 1231`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit82_eq :
    (oddPsiCwLit82 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1226 5) (zBias 256 (25 * 5)) := by
  cega

/-- The group row of odd group `83` (modes `1231`, …, `1235`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit83 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1231 5) (zBias 256 (25 * 5))))

/-- The stored odd group `83` (kind `azimuthal`, degree `72`, modes `1231 ≤ k < 1236`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit83_eq :
    (oddPsiCwLit83 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1231 5) (zBias 256 (25 * 5)) := by
  cega

/-- The group row of odd group `84` (modes `1236`, …, `1239`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit84 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1236 4) (zBias 256 (25 * 4))))

/-- The stored odd group `84` (kind `azimuthal`, degree `74`, modes `1236 ≤ k < 1240`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit84_eq :
    (oddPsiCwLit84 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1236 4) (zBias 256 (25 * 4)) := by
  cega

/-- The group row of odd group `85` (modes `1240`, …, `1243`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit85 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1240 4) (zBias 256 (25 * 4))))

/-- The stored odd group `85` (kind `azimuthal`, degree `76`, modes `1240 ≤ k < 1244`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit85_eq :
    (oddPsiCwLit85 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1240 4) (zBias 256 (25 * 4)) := by
  cega

/-- The group row of odd group `86` (modes `1244`, …, `1246`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit86 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1244 3) (zBias 256 (25 * 3))))

/-- The stored odd group `86` (kind `azimuthal`, degree `78`, modes `1244 ≤ k < 1247`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit86_eq :
    (oddPsiCwLit86 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1244 3) (zBias 256 (25 * 3)) := by
  cega

/-- The group row of odd group `87` (modes `1247`, …, `1249`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit87 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1247 3) (zBias 256 (25 * 3))))

/-- The stored odd group `87` (kind `azimuthal`, degree `80`, modes `1247 ≤ k < 1250`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit87_eq :
    (oddPsiCwLit87 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1247 3) (zBias 256 (25 * 3)) := by
  cega

/-- The group row of odd group `88` (modes `1250`, …, `1251`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit88 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1250 2) (zBias 256 (25 * 2))))

/-- The stored odd group `88` (kind `azimuthal`, degree `82`, modes `1250 ≤ k < 1252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit88_eq :
    (oddPsiCwLit88 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1250 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `89` (modes `1252`, …, `1253`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit89 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1252 2) (zBias 256 (25 * 2))))

/-- The stored odd group `89` (kind `azimuthal`, degree `84`, modes `1252 ≤ k < 1254`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit89_eq :
    (oddPsiCwLit89 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1252 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `90` (modes `1254`, …, `1255`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit90 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1254 2) (zBias 256 (25 * 2))))

/-- The stored odd group `90` (kind `azimuthal`, degree `86`, modes `1254 ≤ k < 1256`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit90_eq :
    (oddPsiCwLit90 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1254 2) (zBias 256 (25 * 2)) := by
  cega

/-- The group row of odd group `91` (modes `1256`, …, `1256`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit91 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1256 1) (zBias 256 (25 * 1))))

/-- The stored odd group `91` (kind `azimuthal`, degree `88`, modes `1256 ≤ k < 1257`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit91_eq :
    (oddPsiCwLit91 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1256 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `92` (modes `1257`, …, `1257`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit92 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1257 1) (zBias 256 (25 * 1))))

/-- The stored odd group `92` (kind `azimuthal`, degree `90`, modes `1257 ≤ k < 1258`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit92_eq :
    (oddPsiCwLit92 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1257 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `93` (modes `1258`, …, `1258`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit93 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1258 1) (zBias 256 (25 * 1))))

/-- The stored odd group `93` (kind `azimuthal`, degree `92`, modes `1258 ≤ k < 1259`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit93_eq :
    (oddPsiCwLit93 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1258 1) (zBias 256 (25 * 1)) := by
  cega

/-- The group row of odd group `94` (modes `1259`, …, `1259`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit94 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1259 1) (zBias 256 (25 * 1))))

/-- The stored odd group `94` (kind `azimuthal`, degree `94`, modes `1259 ≤ k < 1260`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit94_eq :
    (oddPsiCwLit94 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 1259 1) (zBias 256 (25 * 1)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
