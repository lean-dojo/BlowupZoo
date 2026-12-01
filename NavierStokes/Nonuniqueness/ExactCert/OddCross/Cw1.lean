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
# Group rows of the fields of a block of the cross family, part 1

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

* `crossPsiCwLit9` to `crossPsiCwLit22` with their equations `crossPsiCwLit9_eq` to
  `crossPsiCwLit22_eq`: the rows of the odd groups `9` to `22`.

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

/-- The group row of the odd group `9` (modes `252`, …, `274`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit9 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 252 23) (zBias 256 (30 * 23))))

/-- The stored odd group `9` (kind `meridional`, degree `19`, modes `252 ≤ k < 275`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 23)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit9_eq :
    (crossPsiCwLit9 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 252 23)
      (zBias 256 (30 * 23)) := by
  have key : decide ((crossPsiCwLit9 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 252 23)
        (zBias 256 (30 * 23))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `10` (modes `275`, …, `297`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit10 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 275 23) (zBias 256 (30 * 23))))

/-- The stored odd group `10` (kind `meridional`, degree `21`, modes `275 ≤ k < 298`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 23)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit10_eq :
    (crossPsiCwLit10 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 275 23)
      (zBias 256 (30 * 23)) := by
  have key : decide ((crossPsiCwLit10 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 275 23)
        (zBias 256 (30 * 23))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `11` (modes `298`, …, `319`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit11 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 298 22) (zBias 256 (30 * 22))))

/-- The stored odd group `11` (kind `meridional`, degree `23`, modes `298 ≤ k < 320`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 22)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit11_eq :
    (crossPsiCwLit11 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 298 22)
      (zBias 256 (30 * 22)) := by
  have key : decide ((crossPsiCwLit11 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 298 22)
        (zBias 256 (30 * 22))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `12` (modes `320`, …, `340`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit12 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 320 21) (zBias 256 (30 * 21))))

/-- The stored odd group `12` (kind `meridional`, degree `25`, modes `320 ≤ k < 341`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 21)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit12_eq :
    (crossPsiCwLit12 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 320 21)
      (zBias 256 (30 * 21)) := by
  have key : decide ((crossPsiCwLit12 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 320 21)
        (zBias 256 (30 * 21))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `13` (modes `341`, …, `360`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit13 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 341 20) (zBias 256 (30 * 20))))

/-- The stored odd group `13` (kind `meridional`, degree `27`, modes `341 ≤ k < 361`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 20)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit13_eq :
    (crossPsiCwLit13 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 341 20)
      (zBias 256 (30 * 20)) := by
  have key : decide ((crossPsiCwLit13 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 341 20)
        (zBias 256 (30 * 20))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `14` (modes `361`, …, `379`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit14 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 361 19) (zBias 256 (30 * 19))))

/-- The stored odd group `14` (kind `meridional`, degree `29`, modes `361 ≤ k < 380`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 19)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit14_eq :
    (crossPsiCwLit14 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 361 19)
      (zBias 256 (30 * 19)) := by
  have key : decide ((crossPsiCwLit14 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 361 19)
        (zBias 256 (30 * 19))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `15` (modes `380`, …, `397`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit15 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 380 18) (zBias 256 (30 * 18))))

/-- The stored odd group `15` (kind `meridional`, degree `31`, modes `380 ≤ k < 398`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 18)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit15_eq :
    (crossPsiCwLit15 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 380 18)
      (zBias 256 (30 * 18)) := by
  have key : decide ((crossPsiCwLit15 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 380 18)
        (zBias 256 (30 * 18))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `16` (modes `398`, …, `415`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit16 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 398 18) (zBias 256 (30 * 18))))

/-- The stored odd group `16` (kind `meridional`, degree `33`, modes `398 ≤ k < 416`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 18)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit16_eq :
    (crossPsiCwLit16 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 398 18)
      (zBias 256 (30 * 18)) := by
  have key : decide ((crossPsiCwLit16 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 398 18)
        (zBias 256 (30 * 18))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `17` (modes `416`, …, `432`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit17 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 416 17) (zBias 256 (30 * 17))))

/-- The stored odd group `17` (kind `meridional`, degree `35`, modes `416 ≤ k < 433`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 17)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit17_eq :
    (crossPsiCwLit17 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 416 17)
      (zBias 256 (30 * 17)) := by
  have key : decide ((crossPsiCwLit17 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 416 17)
        (zBias 256 (30 * 17))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `18` (modes `433`, …, `448`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit18 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 433 16) (zBias 256 (30 * 16))))

/-- The stored odd group `18` (kind `meridional`, degree `37`, modes `433 ≤ k < 449`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 16)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit18_eq :
    (crossPsiCwLit18 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 433 16)
      (zBias 256 (30 * 16)) := by
  have key : decide ((crossPsiCwLit18 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 433 16)
        (zBias 256 (30 * 16))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `19` (modes `449`, …, `463`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit19 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 449 15) (zBias 256 (30 * 15))))

/-- The stored odd group `19` (kind `meridional`, degree `39`, modes `449 ≤ k < 464`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 15)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit19_eq :
    (crossPsiCwLit19 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 449 15)
      (zBias 256 (30 * 15)) := by
  have key : decide ((crossPsiCwLit19 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 449 15)
        (zBias 256 (30 * 15))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `20` (modes `464`, …, `478`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit20 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 464 15) (zBias 256 (30 * 15))))

/-- The stored odd group `20` (kind `meridional`, degree `41`, modes `464 ≤ k < 479`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 15)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit20_eq :
    (crossPsiCwLit20 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 464 15)
      (zBias 256 (30 * 15)) := by
  have key : decide ((crossPsiCwLit20 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 464 15)
        (zBias 256 (30 * 15))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `21` (modes `479`, …, `492`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit21 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 479 14) (zBias 256 (30 * 14))))

/-- The stored odd group `21` (kind `meridional`, degree `43`, modes `479 ≤ k < 493`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 14)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit21_eq :
    (crossPsiCwLit21 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 479 14)
      (zBias 256 (30 * 14)) := by
  have key : decide ((crossPsiCwLit21 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 479 14)
        (zBias 256 (30 * 14))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `22` (modes `493`, …, `505`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit22 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 493 13) (zBias 256 (30 * 13))))

/-- The stored odd group `22` (kind `meridional`, degree `45`, modes `493 ≤ k < 506`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 13)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit22_eq :
    (crossPsiCwLit22 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 493 13)
      (zBias 256 (30 * 13)) := by
  have key : decide ((crossPsiCwLit22 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 493 13)
        (zBias 256 (30 * 13))) = true := by
    cega [fast]
  exact of_decide_eq_true key

end NavierStokes.Nonuniqueness.Exact.November
