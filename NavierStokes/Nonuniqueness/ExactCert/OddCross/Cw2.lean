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
# Group rows of the fields of a block of the cross family, part 2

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

* `crossPsiCwLit23` to `crossPsiCwLit51` with their equations `crossPsiCwLit23_eq` to
  `crossPsiCwLit51_eq`: the rows of the odd groups `23` to `51`.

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

/-- The group row of the odd group `23` (modes `506`, …, `517`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit23 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 506 12) (zBias 256 (30 * 12))))

/-- The stored odd group `23` (kind `meridional`, degree `47`, modes `506 ≤ k < 518`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 12)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit23_eq :
    (crossPsiCwLit23 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 506 12)
      (zBias 256 (30 * 12)) := by
  have key : decide ((crossPsiCwLit23 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 506 12)
        (zBias 256 (30 * 12))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `24` (modes `518`, …, `529`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit24 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 518 12) (zBias 256 (30 * 12))))

/-- The stored odd group `24` (kind `meridional`, degree `49`, modes `518 ≤ k < 530`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 12)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit24_eq :
    (crossPsiCwLit24 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 518 12)
      (zBias 256 (30 * 12)) := by
  have key : decide ((crossPsiCwLit24 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 518 12)
        (zBias 256 (30 * 12))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `25` (modes `530`, …, `540`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit25 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 530 11) (zBias 256 (30 * 11))))

/-- The stored odd group `25` (kind `meridional`, degree `51`, modes `530 ≤ k < 541`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 11)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit25_eq :
    (crossPsiCwLit25 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 530 11)
      (zBias 256 (30 * 11)) := by
  have key : decide ((crossPsiCwLit25 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 530 11)
        (zBias 256 (30 * 11))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `26` (modes `541`, …, `550`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit26 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 541 10) (zBias 256 (30 * 10))))

/-- The stored odd group `26` (kind `meridional`, degree `53`, modes `541 ≤ k < 551`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 10)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit26_eq :
    (crossPsiCwLit26 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 541 10)
      (zBias 256 (30 * 10)) := by
  have key : decide ((crossPsiCwLit26 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 541 10)
        (zBias 256 (30 * 10))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `27` (modes `551`, …, `560`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit27 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 551 10) (zBias 256 (30 * 10))))

/-- The stored odd group `27` (kind `meridional`, degree `55`, modes `551 ≤ k < 561`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 10)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit27_eq :
    (crossPsiCwLit27 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 551 10)
      (zBias 256 (30 * 10)) := by
  have key : decide ((crossPsiCwLit27 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 551 10)
        (zBias 256 (30 * 10))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `28` (modes `561`, …, `569`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit28 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 561 9) (zBias 256 (30 * 9))))

/-- The stored odd group `28` (kind `meridional`, degree `57`, modes `561 ≤ k < 570`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 9)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit28_eq :
    (crossPsiCwLit28 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 561 9)
      (zBias 256 (30 * 9)) := by
  have key : decide ((crossPsiCwLit28 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 561 9)
        (zBias 256 (30 * 9))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `29` (modes `570`, …, `578`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit29 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 570 9) (zBias 256 (30 * 9))))

/-- The stored odd group `29` (kind `meridional`, degree `59`, modes `570 ≤ k < 579`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 9)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit29_eq :
    (crossPsiCwLit29 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 570 9)
      (zBias 256 (30 * 9)) := by
  have key : decide ((crossPsiCwLit29 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 570 9)
        (zBias 256 (30 * 9))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `30` (modes `579`, …, `586`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit30 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 579 8) (zBias 256 (30 * 8))))

/-- The stored odd group `30` (kind `meridional`, degree `61`, modes `579 ≤ k < 587`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 8)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit30_eq :
    (crossPsiCwLit30 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 579 8)
      (zBias 256 (30 * 8)) := by
  have key : decide ((crossPsiCwLit30 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 579 8)
        (zBias 256 (30 * 8))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `31` (modes `587`, …, `593`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit31 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 587 7) (zBias 256 (30 * 7))))

/-- The stored odd group `31` (kind `meridional`, degree `63`, modes `587 ≤ k < 594`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 7)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit31_eq :
    (crossPsiCwLit31 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 587 7)
      (zBias 256 (30 * 7)) := by
  have key : decide ((crossPsiCwLit31 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 587 7)
        (zBias 256 (30 * 7))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `32` (modes `594`, …, `600`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit32 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 594 7) (zBias 256 (30 * 7))))

/-- The stored odd group `32` (kind `meridional`, degree `65`, modes `594 ≤ k < 601`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 7)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit32_eq :
    (crossPsiCwLit32 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 594 7)
      (zBias 256 (30 * 7)) := by
  have key : decide ((crossPsiCwLit32 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 594 7)
        (zBias 256 (30 * 7))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `33` (modes `601`, …, `606`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit33 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 601 6) (zBias 256 (30 * 6))))

/-- The stored odd group `33` (kind `meridional`, degree `67`, modes `601 ≤ k < 607`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 6)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit33_eq :
    (crossPsiCwLit33 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 601 6)
      (zBias 256 (30 * 6)) := by
  have key : decide ((crossPsiCwLit33 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 601 6)
        (zBias 256 (30 * 6))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `34` (modes `607`, …, `612`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit34 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 607 6) (zBias 256 (30 * 6))))

/-- The stored odd group `34` (kind `meridional`, degree `69`, modes `607 ≤ k < 613`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 6)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit34_eq :
    (crossPsiCwLit34 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 607 6)
      (zBias 256 (30 * 6)) := by
  have key : decide ((crossPsiCwLit34 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 607 6)
        (zBias 256 (30 * 6))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `35` (modes `613`, …, `617`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit35 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 613 5) (zBias 256 (30 * 5))))

/-- The stored odd group `35` (kind `meridional`, degree `71`, modes `613 ≤ k < 618`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 5)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit35_eq :
    (crossPsiCwLit35 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 613 5)
      (zBias 256 (30 * 5)) := by
  have key : decide ((crossPsiCwLit35 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 613 5)
        (zBias 256 (30 * 5))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `36` (modes `618`, …, `622`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit36 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 618 5) (zBias 256 (30 * 5))))

/-- The stored odd group `36` (kind `meridional`, degree `73`, modes `618 ≤ k < 623`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 5)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit36_eq :
    (crossPsiCwLit36 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 618 5)
      (zBias 256 (30 * 5)) := by
  have key : decide ((crossPsiCwLit36 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 618 5)
        (zBias 256 (30 * 5))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `37` (modes `623`, …, `626`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit37 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 623 4) (zBias 256 (30 * 4))))

/-- The stored odd group `37` (kind `meridional`, degree `75`, modes `623 ≤ k < 627`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 4)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit37_eq :
    (crossPsiCwLit37 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 623 4)
      (zBias 256 (30 * 4)) := by
  have key : decide ((crossPsiCwLit37 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 623 4)
        (zBias 256 (30 * 4))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `38` (modes `627`, …, `630`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit38 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 627 4) (zBias 256 (30 * 4))))

/-- The stored odd group `38` (kind `meridional`, degree `77`, modes `627 ≤ k < 631`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 4)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit38_eq :
    (crossPsiCwLit38 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 627 4)
      (zBias 256 (30 * 4)) := by
  have key : decide ((crossPsiCwLit38 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 627 4)
        (zBias 256 (30 * 4))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `39` (modes `631`, …, `633`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit39 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 631 3) (zBias 256 (30 * 3))))

/-- The stored odd group `39` (kind `meridional`, degree `79`, modes `631 ≤ k < 634`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 3)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit39_eq :
    (crossPsiCwLit39 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 631 3)
      (zBias 256 (30 * 3)) := by
  have key : decide ((crossPsiCwLit39 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 631 3)
        (zBias 256 (30 * 3))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `40` (modes `634`, …, `636`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit40 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 634 3) (zBias 256 (30 * 3))))

/-- The stored odd group `40` (kind `meridional`, degree `81`, modes `634 ≤ k < 637`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 3)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit40_eq :
    (crossPsiCwLit40 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 634 3)
      (zBias 256 (30 * 3)) := by
  have key : decide ((crossPsiCwLit40 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 634 3)
        (zBias 256 (30 * 3))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `41` (modes `637`, …, `638`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit41 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 637 2) (zBias 256 (30 * 2))))

/-- The stored odd group `41` (kind `meridional`, degree `83`, modes `637 ≤ k < 639`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit41_eq :
    (crossPsiCwLit41 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 637 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit41 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 637 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `42` (modes `639`, …, `640`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit42 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 639 2) (zBias 256 (30 * 2))))

/-- The stored odd group `42` (kind `meridional`, degree `85`, modes `639 ≤ k < 641`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit42_eq :
    (crossPsiCwLit42 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 639 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit42 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 639 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `43` (modes `641`, …, `642`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit43 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 641 2) (zBias 256 (30 * 2))))

/-- The stored odd group `43` (kind `meridional`, degree `87`, modes `641 ≤ k < 643`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 2)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit43_eq :
    (crossPsiCwLit43 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 641 2)
      (zBias 256 (30 * 2)) := by
  have key : decide ((crossPsiCwLit43 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 641 2)
        (zBias 256 (30 * 2))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `44` (modes `643`, …, `643`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit44 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 643 1) (zBias 256 (30 * 1))))

/-- The stored odd group `44` (kind `meridional`, degree `89`, modes `643 ≤ k < 644`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit44_eq :
    (crossPsiCwLit44 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 643 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit44 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 643 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `45` (modes `644`, …, `644`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit45 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 644 1) (zBias 256 (30 * 1))))

/-- The stored odd group `45` (kind `meridional`, degree `91`, modes `644 ≤ k < 645`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit45_eq :
    (crossPsiCwLit45 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 644 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit45 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 644 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `46` (modes `645`, …, `645`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit46 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 645 1) (zBias 256 (30 * 1))))

/-- The stored odd group `46` (kind `meridional`, degree `93`, modes `645 ≤ k < 646`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit46_eq :
    (crossPsiCwLit46 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 645 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit46 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 645 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `47` (modes `646`, …, `646`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit47 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 646 1) (zBias 256 (30 * 1))))

/-- The stored odd group `47` (kind `meridional`, degree `95`, modes `646 ≤ k < 647`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 1)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit47_eq :
    (crossPsiCwLit47 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 646 1)
      (zBias 256 (30 * 1)) := by
  have key : decide ((crossPsiCwLit47 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 646 1)
        (zBias 256 (30 * 1))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `48` (modes `647`, …, `677`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit48 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 647 31) (zBias 256 (30 * 31))))

/-- The stored odd group `48` (kind `azimuthal`, degree `2`, modes `647 ≤ k < 678`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 31)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit48_eq :
    (crossPsiCwLit48 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 647 31)
      (zBias 256 (30 * 31)) := by
  have key : decide ((crossPsiCwLit48 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 647 31)
        (zBias 256 (30 * 31))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `49` (modes `678`, …, `707`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit49 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 678 30) (zBias 256 (30 * 30))))

/-- The stored odd group `49` (kind `azimuthal`, degree `4`, modes `678 ≤ k < 708`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 30)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit49_eq :
    (crossPsiCwLit49 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 678 30)
      (zBias 256 (30 * 30)) := by
  have key : decide ((crossPsiCwLit49 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 678 30)
        (zBias 256 (30 * 30))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `50` (modes `708`, …, `736`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit50 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 708 29) (zBias 256 (30 * 29))))

/-- The stored odd group `50` (kind `azimuthal`, degree `6`, modes `708 ≤ k < 737`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 29)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit50_eq :
    (crossPsiCwLit50 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 708 29)
      (zBias 256 (30 * 29)) := by
  have key : decide ((crossPsiCwLit50 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 708 29)
        (zBias 256 (30 * 29))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `51` (modes `737`, …, `764`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit51 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 737 28) (zBias 256 (30 * 28))))

/-- The stored odd group `51` (kind `azimuthal`, degree `8`, modes `737 ≤ k < 765`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 28)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit51_eq :
    (crossPsiCwLit51 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 737 28)
      (zBias 256 (30 * 28)) := by
  have key : decide ((crossPsiCwLit51 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 737 28)
        (zBias 256 (30 * 28))) = true := by
    cega [fast]
  exact of_decide_eq_true key

end NavierStokes.Nonuniqueness.Exact.November
