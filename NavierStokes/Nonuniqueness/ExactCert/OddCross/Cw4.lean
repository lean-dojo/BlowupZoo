/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossNumerators
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.CrossNumerators

/-!
# Group rows of the fields of a block of the cross family, part 4

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) is computed by level 8's kernel of the rows of
the fields, which reads, for every group of ball modes of one kind and degree, one packed row of
the coefficients of the fields on the modes of the group. Which rows are they for a list of `30`
fields, the `25` odd eigenvectors of `eig.mat` and `5` fields without modes?

## The idea

The row of a group is level 8's `groupCwRow` of the coefficients
`rowCw oddRadialMode crossPsiNum`: the numerator of the signed coordinate on the grid `2⁻⁹⁶` times
the weight of the mode on the grid `2⁻⁶⁴`, `30` fields at the field stride `30`; the last `5`
fields have the numerator `0`. Each row is computed when the module is elaborated and stored with
a bias as one natural number, and the kernel checks that the stored number is the row.

## Main results

All for one example, the odd eigenvectors of the November data.

* `crossPsiCwLit63` to `crossPsiCwLit94` with their equations `crossPsiCwLit63_eq` to
  `crossPsiCwLit94_eq`: the rows of the odd groups `63` to `94`.

## Relations

`rowCw` is of `Exact/Forcing/RowPrograms.lean`, `crossPsiNum` of
`Exact/Forcing/CrossNumerators.lean`, `groupCwRow` and `wfixOf` are level 8's
(`Ball/QGram/SectorData.lean`). The rows of the `25` eigenvectors at the stride `25` are in
`ExactCert/Forcing/PsiData/`. `PsiData.lean` of this folder collects the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The group row of the odd group `63` (modes `1013`, …, `1030`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit63 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1013 18) (zBias 256 (30 * 18))))

/-- The stored odd group `63` (kind `azimuthal`, degree `32`, modes `1013 ≤ k < 1031`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 18)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit63_eq :
    (crossPsiCwLit63 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1013 18)
      (zBias 256 (30 * 18)) := by
  have key : decide ((crossPsiCwLit63 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1013 18)
        (zBias 256 (30 * 18))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `64` (modes `1031`, …, `1047`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit64 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1031 17) (zBias 256 (30 * 17))))

/-- The stored odd group `64` (kind `azimuthal`, degree `34`, modes `1031 ≤ k < 1048`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 17)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit64_eq :
    (crossPsiCwLit64 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1031 17)
      (zBias 256 (30 * 17)) := by
  have key : decide ((crossPsiCwLit64 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1031 17)
        (zBias 256 (30 * 17))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `65` (modes `1048`, …, `1063`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit65 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1048 16) (zBias 256 (30 * 16))))

/-- The stored odd group `65` (kind `azimuthal`, degree `36`, modes `1048 ≤ k < 1064`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 16)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit65_eq :
    (crossPsiCwLit65 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1048 16)
      (zBias 256 (30 * 16)) := by
  have key : decide ((crossPsiCwLit65 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1048 16)
        (zBias 256 (30 * 16))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `66` (modes `1064`, …, `1078`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit66 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1064 15) (zBias 256 (30 * 15))))

/-- The stored odd group `66` (kind `azimuthal`, degree `38`, modes `1064 ≤ k < 1079`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 15)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit66_eq :
    (crossPsiCwLit66 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1064 15)
      (zBias 256 (30 * 15)) := by
  have key : decide ((crossPsiCwLit66 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1064 15)
        (zBias 256 (30 * 15))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `67` (modes `1079`, …, `1092`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit67 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1079 14) (zBias 256 (30 * 14))))

/-- The stored odd group `67` (kind `azimuthal`, degree `40`, modes `1079 ≤ k < 1093`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 14)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit67_eq :
    (crossPsiCwLit67 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1079 14)
      (zBias 256 (30 * 14)) := by
  have key : decide ((crossPsiCwLit67 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1079 14)
        (zBias 256 (30 * 14))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `68` (modes `1093`, …, `1106`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit68 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1093 14) (zBias 256 (30 * 14))))

/-- The stored odd group `68` (kind `azimuthal`, degree `42`, modes `1093 ≤ k < 1107`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 14)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit68_eq :
    (crossPsiCwLit68 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1093 14)
      (zBias 256 (30 * 14)) := by
  have key : decide ((crossPsiCwLit68 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1093 14)
        (zBias 256 (30 * 14))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `69` (modes `1107`, …, `1119`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit69 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1107 13) (zBias 256 (30 * 13))))

/-- The stored odd group `69` (kind `azimuthal`, degree `44`, modes `1107 ≤ k < 1120`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 13)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit69_eq :
    (crossPsiCwLit69 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1107 13)
      (zBias 256 (30 * 13)) := by
  have key : decide ((crossPsiCwLit69 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1107 13)
        (zBias 256 (30 * 13))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `70` (modes `1120`, …, `1131`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit70 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1120 12) (zBias 256 (30 * 12))))

/-- The stored odd group `70` (kind `azimuthal`, degree `46`, modes `1120 ≤ k < 1132`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 12)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit70_eq :
    (crossPsiCwLit70 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1120 12)
      (zBias 256 (30 * 12)) := by
  have key : decide ((crossPsiCwLit70 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1120 12)
        (zBias 256 (30 * 12))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `71` (modes `1132`, …, `1143`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit71 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1132 12) (zBias 256 (30 * 12))))

/-- The stored odd group `71` (kind `azimuthal`, degree `48`, modes `1132 ≤ k < 1144`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 12)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit71_eq :
    (crossPsiCwLit71 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1132 12)
      (zBias 256 (30 * 12)) := by
  have key : decide ((crossPsiCwLit71 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1132 12)
        (zBias 256 (30 * 12))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `72` (modes `1144`, …, `1154`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit72 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1144 11) (zBias 256 (30 * 11))))

/-- The stored odd group `72` (kind `azimuthal`, degree `50`, modes `1144 ≤ k < 1155`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 11)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit72_eq :
    (crossPsiCwLit72 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1144 11)
      (zBias 256 (30 * 11)) := by
  have key : decide ((crossPsiCwLit72 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1144 11)
        (zBias 256 (30 * 11))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `73` (modes `1155`, …, `1164`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit73 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1155 10) (zBias 256 (30 * 10))))

/-- The stored odd group `73` (kind `azimuthal`, degree `52`, modes `1155 ≤ k < 1165`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 10)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit73_eq :
    (crossPsiCwLit73 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1155 10)
      (zBias 256 (30 * 10)) := by
  have key : decide ((crossPsiCwLit73 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1155 10)
        (zBias 256 (30 * 10))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `74` (modes `1165`, …, `1174`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit74 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1165 10) (zBias 256 (30 * 10))))

/-- The stored odd group `74` (kind `azimuthal`, degree `54`, modes `1165 ≤ k < 1175`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 10)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit74_eq :
    (crossPsiCwLit74 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1165 10)
      (zBias 256 (30 * 10)) := by
  have key : decide ((crossPsiCwLit74 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1165 10)
        (zBias 256 (30 * 10))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `75` (modes `1175`, …, `1183`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit75 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1175 9) (zBias 256 (30 * 9))))

/-- The stored odd group `75` (kind `azimuthal`, degree `56`, modes `1175 ≤ k < 1184`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 9)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit75_eq :
    (crossPsiCwLit75 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1175 9)
      (zBias 256 (30 * 9)) := by
  have key : decide ((crossPsiCwLit75 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1175 9)
        (zBias 256 (30 * 9))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `76` (modes `1184`, …, `1191`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit76 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1184 8) (zBias 256 (30 * 8))))

/-- The stored odd group `76` (kind `azimuthal`, degree `58`, modes `1184 ≤ k < 1192`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 8)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit76_eq :
    (crossPsiCwLit76 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1184 8)
      (zBias 256 (30 * 8)) := by
  have key : decide ((crossPsiCwLit76 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1184 8)
        (zBias 256 (30 * 8))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `77` (modes `1192`, …, `1199`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit77 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1192 8) (zBias 256 (30 * 8))))

/-- The stored odd group `77` (kind `azimuthal`, degree `60`, modes `1192 ≤ k < 1200`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 8)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit77_eq :
    (crossPsiCwLit77 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1192 8)
      (zBias 256 (30 * 8)) := by
  have key : decide ((crossPsiCwLit77 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1192 8)
        (zBias 256 (30 * 8))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `78` (modes `1200`, …, `1206`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit78 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1200 7) (zBias 256 (30 * 7))))

/-- The stored odd group `78` (kind `azimuthal`, degree `62`, modes `1200 ≤ k < 1207`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 7)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit78_eq :
    (crossPsiCwLit78 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1200 7)
      (zBias 256 (30 * 7)) := by
  have key : decide ((crossPsiCwLit78 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1200 7)
        (zBias 256 (30 * 7))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `79` (modes `1207`, …, `1213`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit79 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1207 7) (zBias 256 (30 * 7))))

/-- The stored odd group `79` (kind `azimuthal`, degree `64`, modes `1207 ≤ k < 1214`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 7)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit79_eq :
    (crossPsiCwLit79 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1207 7)
      (zBias 256 (30 * 7)) := by
  have key : decide ((crossPsiCwLit79 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1207 7)
        (zBias 256 (30 * 7))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `80` (modes `1214`, …, `1219`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit80 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1214 6) (zBias 256 (30 * 6))))

/-- The stored odd group `80` (kind `azimuthal`, degree `66`, modes `1214 ≤ k < 1220`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 6)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit80_eq :
    (crossPsiCwLit80 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1214 6)
      (zBias 256 (30 * 6)) := by
  have key : decide ((crossPsiCwLit80 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1214 6)
        (zBias 256 (30 * 6))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `81` (modes `1220`, …, `1225`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit81 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1220 6) (zBias 256 (30 * 6))))

/-- The stored odd group `81` (kind `azimuthal`, degree `68`, modes `1220 ≤ k < 1226`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 6)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit81_eq :
    (crossPsiCwLit81 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1220 6)
      (zBias 256 (30 * 6)) := by
  have key : decide ((crossPsiCwLit81 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1220 6)
        (zBias 256 (30 * 6))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `82` (modes `1226`, …, `1230`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit82 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1226 5) (zBias 256 (30 * 5))))

/-- The stored odd group `82` (kind `azimuthal`, degree `70`, modes `1226 ≤ k < 1231`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 5)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit82_eq :
    (crossPsiCwLit82 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1226 5)
      (zBias 256 (30 * 5)) := by
  have key : decide ((crossPsiCwLit82 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1226 5)
        (zBias 256 (30 * 5))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `83` (modes `1231`, …, `1235`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit83 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1231 5) (zBias 256 (30 * 5))))

/-- The stored odd group `83` (kind `azimuthal`, degree `72`, modes `1231 ≤ k < 1236`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 5)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit83_eq :
    (crossPsiCwLit83 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1231 5)
      (zBias 256 (30 * 5)) := by
  have key : decide ((crossPsiCwLit83 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1231 5)
        (zBias 256 (30 * 5))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `84` (modes `1236`, …, `1239`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit84 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1236 4) (zBias 256 (30 * 4))))

/-- The stored odd group `84` (kind `azimuthal`, degree `74`, modes `1236 ≤ k < 1240`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 4)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit84_eq :
    (crossPsiCwLit84 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1236 4)
      (zBias 256 (30 * 4)) := by
  have key : decide ((crossPsiCwLit84 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1236 4)
        (zBias 256 (30 * 4))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `85` (modes `1240`, …, `1243`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit85 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1240 4) (zBias 256 (30 * 4))))

/-- The stored odd group `85` (kind `azimuthal`, degree `76`, modes `1240 ≤ k < 1244`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 4)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit85_eq :
    (crossPsiCwLit85 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1240 4)
      (zBias 256 (30 * 4)) := by
  have key : decide ((crossPsiCwLit85 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1240 4)
        (zBias 256 (30 * 4))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `86` (modes `1244`, …, `1246`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit86 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1244 3) (zBias 256 (30 * 3))))

/-- The stored odd group `86` (kind `azimuthal`, degree `78`, modes `1244 ≤ k < 1247`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 3)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit86_eq :
    (crossPsiCwLit86 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1244 3)
      (zBias 256 (30 * 3)) := by
  have key : decide ((crossPsiCwLit86 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1244 3)
        (zBias 256 (30 * 3))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `87` (modes `1247`, …, `1249`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit87 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1247 3) (zBias 256 (30 * 3))))

/-- The stored odd group `87` (kind `azimuthal`, degree `80`, modes `1247 ≤ k < 1250`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 3)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit87_eq :
    (crossPsiCwLit87 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1247 3)
      (zBias 256 (30 * 3)) := by
  have key : decide ((crossPsiCwLit87 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1247 3)
        (zBias 256 (30 * 3))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `88` (modes `1250`, …, `1251`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit88 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1250 2) (zBias 256 (30 * 2))))

/-- The stored odd group `88` (kind `azimuthal`, degree `82`, modes `1250 ≤ k < 1252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit88_eq :
    (crossPsiCwLit88 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1250 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit88 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1250 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `89` (modes `1252`, …, `1253`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit89 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1252 2) (zBias 256 (30 * 2))))

/-- The stored odd group `89` (kind `azimuthal`, degree `84`, modes `1252 ≤ k < 1254`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit89_eq :
    (crossPsiCwLit89 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1252 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit89 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1252 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `90` (modes `1254`, …, `1255`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit90 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1254 2) (zBias 256 (30 * 2))))

/-- The stored odd group `90` (kind `azimuthal`, degree `86`, modes `1254 ≤ k < 1256`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit90_eq :
    (crossPsiCwLit90 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1254 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit90 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1254 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `91` (modes `1256`, …, `1256`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit91 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1256 1) (zBias 256 (30 * 1))))

/-- The stored odd group `91` (kind `azimuthal`, degree `88`, modes `1256 ≤ k < 1257`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit91_eq :
    (crossPsiCwLit91 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1256 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit91 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1256 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `92` (modes `1257`, …, `1257`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit92 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1257 1) (zBias 256 (30 * 1))))

/-- The stored odd group `92` (kind `azimuthal`, degree `90`, modes `1257 ≤ k < 1258`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit92_eq :
    (crossPsiCwLit92 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1257 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit92 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1257 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `93` (modes `1258`, …, `1258`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit93 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1258 1) (zBias 256 (30 * 1))))

/-- The stored odd group `93` (kind `azimuthal`, degree `92`, modes `1258 ≤ k < 1259`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit93_eq :
    (crossPsiCwLit93 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1258 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit93 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1258 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `94` (modes `1259`, …, `1259`) of the `30` fields of a block
of the cross family, plus the bias. -/
def crossPsiCwLit94 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1259 1) (zBias 256 (30 * 1))))

/-- The stored odd group `94` (kind `azimuthal`, degree `94`, modes `1259 ≤ k < 1260`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit94_eq :
    (crossPsiCwLit94 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1259 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit94 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 1259 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

end NavierStokes.Nonuniqueness.Exact.November
