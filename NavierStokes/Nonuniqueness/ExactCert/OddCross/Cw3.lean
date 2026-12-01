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
# Group rows of the fields of a block of the cross family, part 3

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

* `crossPsiCwLit52` to `crossPsiCwLit62` with their equations `crossPsiCwLit52_eq` to
  `crossPsiCwLit62_eq`: the rows of the odd groups `52` to `62`.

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

/-- The group row of the odd group `52` (modes `765`, …, `791`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit52 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 765 27) (zBias 256 (30 * 27))))

/-- The stored odd group `52` (kind `azimuthal`, degree `10`, modes `765 ≤ k < 792`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 27)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit52_eq :
    (crossPsiCwLit52 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 765 27)
      (zBias 256 (30 * 27)) := by
  have key : decide ((crossPsiCwLit52 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 765 27)
        (zBias 256 (30 * 27))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `53` (modes `792`, …, `817`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit53 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 792 26) (zBias 256 (30 * 26))))

/-- The stored odd group `53` (kind `azimuthal`, degree `12`, modes `792 ≤ k < 818`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 26)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit53_eq :
    (crossPsiCwLit53 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 792 26)
      (zBias 256 (30 * 26)) := by
  have key : decide ((crossPsiCwLit53 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 792 26)
        (zBias 256 (30 * 26))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `54` (modes `818`, …, `842`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit54 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 818 25) (zBias 256 (30 * 25))))

/-- The stored odd group `54` (kind `azimuthal`, degree `14`, modes `818 ≤ k < 843`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 25)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit54_eq :
    (crossPsiCwLit54 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 818 25)
      (zBias 256 (30 * 25)) := by
  have key : decide ((crossPsiCwLit54 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 818 25)
        (zBias 256 (30 * 25))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `55` (modes `843`, …, `866`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit55 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 843 24) (zBias 256 (30 * 24))))

/-- The stored odd group `55` (kind `azimuthal`, degree `16`, modes `843 ≤ k < 867`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 24)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit55_eq :
    (crossPsiCwLit55 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 843 24)
      (zBias 256 (30 * 24)) := by
  have key : decide ((crossPsiCwLit55 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 843 24)
        (zBias 256 (30 * 24))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `56` (modes `867`, …, `889`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit56 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 867 23) (zBias 256 (30 * 23))))

/-- The stored odd group `56` (kind `azimuthal`, degree `18`, modes `867 ≤ k < 890`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 23)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit56_eq :
    (crossPsiCwLit56 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 867 23)
      (zBias 256 (30 * 23)) := by
  have key : decide ((crossPsiCwLit56 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 867 23)
        (zBias 256 (30 * 23))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `57` (modes `890`, …, `912`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit57 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 890 23) (zBias 256 (30 * 23))))

/-- The stored odd group `57` (kind `azimuthal`, degree `20`, modes `890 ≤ k < 913`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 23)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit57_eq :
    (crossPsiCwLit57 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 890 23)
      (zBias 256 (30 * 23)) := by
  have key : decide ((crossPsiCwLit57 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 890 23)
        (zBias 256 (30 * 23))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `58` (modes `913`, …, `934`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit58 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 913 22) (zBias 256 (30 * 22))))

/-- The stored odd group `58` (kind `azimuthal`, degree `22`, modes `913 ≤ k < 935`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 22)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit58_eq :
    (crossPsiCwLit58 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 913 22)
      (zBias 256 (30 * 22)) := by
  have key : decide ((crossPsiCwLit58 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 913 22)
        (zBias 256 (30 * 22))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `59` (modes `935`, …, `955`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit59 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 935 21) (zBias 256 (30 * 21))))

/-- The stored odd group `59` (kind `azimuthal`, degree `24`, modes `935 ≤ k < 956`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 21)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit59_eq :
    (crossPsiCwLit59 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 935 21)
      (zBias 256 (30 * 21)) := by
  have key : decide ((crossPsiCwLit59 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 935 21)
        (zBias 256 (30 * 21))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `60` (modes `956`, …, `975`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit60 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 956 20) (zBias 256 (30 * 20))))

/-- The stored odd group `60` (kind `azimuthal`, degree `26`, modes `956 ≤ k < 976`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 20)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit60_eq :
    (crossPsiCwLit60 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 956 20)
      (zBias 256 (30 * 20)) := by
  have key : decide ((crossPsiCwLit60 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 956 20)
        (zBias 256 (30 * 20))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `61` (modes `976`, …, `994`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit61 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 976 19) (zBias 256 (30 * 19))))

/-- The stored odd group `61` (kind `azimuthal`, degree `28`, modes `976 ≤ k < 995`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 19)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit61_eq :
    (crossPsiCwLit61 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 976 19)
      (zBias 256 (30 * 19)) := by
  have key : decide ((crossPsiCwLit61 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 976 19)
        (zBias 256 (30 * 19))) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- The group row of the odd group `62` (modes `995`, …, `1012`) of the `30` fields of a block of
the cross family, plus the bias. -/
def crossPsiCwLit62 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 995 18) (zBias 256 (30 * 18))))

/-- The stored odd group `62` (kind `azimuthal`, degree `30`, modes `995 ≤ k < 1013`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (30 * 18)`: `30` fields at the field stride `30`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem crossPsiCwLit62_eq :
    (crossPsiCwLit62 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 995 18)
      (zBias 256 (30 * 18)) := by
  have key : decide ((crossPsiCwLit62 : ℤ) = Int.add
        (groupCwRow (rowCw oddRadialMode crossPsiNum) 30 30 995 18)
        (zBias 256 (30 * 18))) = true := by
    cega [fast]
  exact of_decide_eq_true key

end NavierStokes.Nonuniqueness.Exact.November
