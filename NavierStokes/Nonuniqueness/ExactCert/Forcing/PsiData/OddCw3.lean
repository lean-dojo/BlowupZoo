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
# Group rows of the odd November eigenvectors, part 3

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

* `oddPsiCwLit52` to `oddPsiCwLit62` with their equations `oddPsiCwLit52_eq` to
  `oddPsiCwLit62_eq`: the rows of the odd groups `52` to `62`.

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

/-- The group row of odd group `52` (modes `765`, …, `791`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit52 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 765 27) (zBias 256 (25 * 27))))

/-- The stored odd group `52` (kind `azimuthal`, degree `10`, modes `765 ≤ k < 792`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 27)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit52_eq :
    (oddPsiCwLit52 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 765 27) (zBias 256 (25 * 27)) := by
  cega

/-- The group row of odd group `53` (modes `792`, …, `817`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit53 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 792 26) (zBias 256 (25 * 26))))

/-- The stored odd group `53` (kind `azimuthal`, degree `12`, modes `792 ≤ k < 818`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 26)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit53_eq :
    (oddPsiCwLit53 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 792 26) (zBias 256 (25 * 26)) := by
  cega

/-- The group row of odd group `54` (modes `818`, …, `842`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit54 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 818 25) (zBias 256 (25 * 25))))

/-- The stored odd group `54` (kind `azimuthal`, degree `14`, modes `818 ≤ k < 843`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 25)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit54_eq :
    (oddPsiCwLit54 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 818 25) (zBias 256 (25 * 25)) := by
  cega

/-- The group row of odd group `55` (modes `843`, …, `866`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit55 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 843 24) (zBias 256 (25 * 24))))

/-- The stored odd group `55` (kind `azimuthal`, degree `16`, modes `843 ≤ k < 867`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 24)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit55_eq :
    (oddPsiCwLit55 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 843 24) (zBias 256 (25 * 24)) := by
  cega

/-- The group row of odd group `56` (modes `867`, …, `889`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit56 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 867 23) (zBias 256 (25 * 23))))

/-- The stored odd group `56` (kind `azimuthal`, degree `18`, modes `867 ≤ k < 890`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit56_eq :
    (oddPsiCwLit56 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 867 23) (zBias 256 (25 * 23)) := by
  cega

/-- The group row of odd group `57` (modes `890`, …, `912`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit57 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 890 23) (zBias 256 (25 * 23))))

/-- The stored odd group `57` (kind `azimuthal`, degree `20`, modes `890 ≤ k < 913`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit57_eq :
    (oddPsiCwLit57 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 890 23) (zBias 256 (25 * 23)) := by
  cega

/-- The group row of odd group `58` (modes `913`, …, `934`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit58 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 913 22) (zBias 256 (25 * 22))))

/-- The stored odd group `58` (kind `azimuthal`, degree `22`, modes `913 ≤ k < 935`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 22)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit58_eq :
    (oddPsiCwLit58 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 913 22) (zBias 256 (25 * 22)) := by
  cega

/-- The group row of odd group `59` (modes `935`, …, `955`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit59 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 935 21) (zBias 256 (25 * 21))))

/-- The stored odd group `59` (kind `azimuthal`, degree `24`, modes `935 ≤ k < 956`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 21)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit59_eq :
    (oddPsiCwLit59 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 935 21) (zBias 256 (25 * 21)) := by
  cega

/-- The group row of odd group `60` (modes `956`, …, `975`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit60 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 956 20) (zBias 256 (25 * 20))))

/-- The stored odd group `60` (kind `azimuthal`, degree `26`, modes `956 ≤ k < 976`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 20)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit60_eq :
    (oddPsiCwLit60 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 956 20) (zBias 256 (25 * 20)) := by
  cega

/-- The group row of odd group `61` (modes `976`, …, `994`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit61 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 976 19) (zBias 256 (25 * 19))))

/-- The stored odd group `61` (kind `azimuthal`, degree `28`, modes `976 ≤ k < 995`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 19)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit61_eq :
    (oddPsiCwLit61 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 976 19) (zBias 256 (25 * 19)) := by
  cega

/-- The group row of odd group `62` (modes `995`, …, `1012`) of the November eigenvectors, plus
the bias. -/
def oddPsiCwLit62 : ℕ :=
  computed_nat% (Int.toNat (Int.add
    (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 995 18) (zBias 256 (25 * 18))))

/-- The stored odd group `62` (kind `azimuthal`, degree `30`, modes `995 ≤ k < 1013`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`: `25` fields at the field stride `25`, the
modes in reversed order, coefficients `2 ^ 160 C w` in slots of `256` bits. -/
theorem oddPsiCwLit62_eq :
    (oddPsiCwLit62 : ℤ) = Int.add
      (groupCwRow (rowCw oddRadialMode oddPsiNum) 25 25 995 18) (zBias 256 (25 * 18)) := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
