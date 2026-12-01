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
# Group rows of the fields of a block of the cross family, part 0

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

* `crossPsiCwLit0` to `crossPsiCwLit8` with their equations `crossPsiCwLit0_eq` to
  `crossPsiCwLit8_eq`: the rows of the odd groups `0` to `8`.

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

/-- The group row of the odd group `0` (modes `0`, …, `31`) of the `30` fields of a block of the
cross family, plus the bias. -/
def crossPsiCwLit0 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 0 32) (zBias 256 (30 * 32))))

/-- The stored odd group `0` (kind `meridional`, degree `1`, modes `0 ≤ k < 32`), cast to `ℤ`, is
its `groupCwRow` plus `zBias 256 (30 * 32)`: `30` fields at the field stride `30`, the modes in
reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit0_eq :
    (crossPsiCwLit0 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 0 32)
      (zBias 256 (30 * 32)) := by
  have key : decide ((crossPsiCwLit0 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 0 32)
        (zBias 256 (30 * 32))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `1` (modes `32`, …, `62`) of the `30` fields of a block of the
cross family, plus the bias. -/
def crossPsiCwLit1 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 32 31) (zBias 256 (30 * 31))))

/-- The stored odd group `1` (kind `meridional`, degree `3`, modes `32 ≤ k < 63`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 31)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit1_eq :
    (crossPsiCwLit1 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 32 31)
      (zBias 256 (30 * 31)) := by
  have key : decide ((crossPsiCwLit1 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 32 31)
        (zBias 256 (30 * 31))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `2` (modes `63`, …, `92`) of the `30` fields of a block of the
cross family, plus the bias. -/
def crossPsiCwLit2 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 63 30) (zBias 256 (30 * 30))))

/-- The stored odd group `2` (kind `meridional`, degree `5`, modes `63 ≤ k < 93`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 30)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit2_eq :
    (crossPsiCwLit2 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 63 30)
      (zBias 256 (30 * 30)) := by
  have key : decide ((crossPsiCwLit2 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 63 30)
        (zBias 256 (30 * 30))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `3` (modes `93`, …, `121`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit3 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 93 29) (zBias 256 (30 * 29))))

/-- The stored odd group `3` (kind `meridional`, degree `7`, modes `93 ≤ k < 122`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 29)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit3_eq :
    (crossPsiCwLit3 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 93 29)
      (zBias 256 (30 * 29)) := by
  have key : decide ((crossPsiCwLit3 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 93 29)
        (zBias 256 (30 * 29))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `4` (modes `122`, …, `149`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit4 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 122 28) (zBias 256 (30 * 28))))

/-- The stored odd group `4` (kind `meridional`, degree `9`, modes `122 ≤ k < 150`), cast to `ℤ`,
is its `groupCwRow` plus `zBias 256 (30 * 28)`: `30` fields at the field stride `30`, the modes
in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit4_eq :
    (crossPsiCwLit4 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 122 28)
      (zBias 256 (30 * 28)) := by
  have key : decide ((crossPsiCwLit4 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 122 28)
        (zBias 256 (30 * 28))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `5` (modes `150`, …, `176`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit5 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 150 27) (zBias 256 (30 * 27))))

/-- The stored odd group `5` (kind `meridional`, degree `11`, modes `150 ≤ k < 177`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 27)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit5_eq :
    (crossPsiCwLit5 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 150 27)
      (zBias 256 (30 * 27)) := by
  have key : decide ((crossPsiCwLit5 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 150 27)
        (zBias 256 (30 * 27))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `6` (modes `177`, …, `202`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit6 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 177 26) (zBias 256 (30 * 26))))

/-- The stored odd group `6` (kind `meridional`, degree `13`, modes `177 ≤ k < 203`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 26)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit6_eq :
    (crossPsiCwLit6 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 177 26)
      (zBias 256 (30 * 26)) := by
  have key : decide ((crossPsiCwLit6 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 177 26)
        (zBias 256 (30 * 26))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `7` (modes `203`, …, `227`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit7 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 203 25) (zBias 256 (30 * 25))))

/-- The stored odd group `7` (kind `meridional`, degree `15`, modes `203 ≤ k < 228`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 25)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit7_eq :
    (crossPsiCwLit7 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 203 25)
      (zBias 256 (30 * 25)) := by
  have key : decide ((crossPsiCwLit7 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 203 25)
        (zBias 256 (30 * 25))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `8` (modes `228`, …, `251`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit8 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 228 24) (zBias 256 (30 * 24))))

/-- The stored odd group `8` (kind `meridional`, degree `17`, modes `228 ≤ k < 252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 24)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit8_eq :
    (crossPsiCwLit8 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 228 24)
      (zBias 256 (30 * 24)) := by
  have key : decide ((crossPsiCwLit8 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 228 24)
        (zBias 256 (30 * 24))) = true := by
    cega [fast]
  exact of_decide_eq_true key

end NavierStokes.Nonuniqueness.Exact.November
