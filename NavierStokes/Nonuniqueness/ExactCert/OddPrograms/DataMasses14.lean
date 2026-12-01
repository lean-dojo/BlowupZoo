/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BudgetPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizes
public import CAS.Numerics.Tactic
public import CAS.Numerics.NatLiteral
import Mathlib.Tactic.IntervalCases

-- Compiled producers used by nat_literal% while elaborating the stored numbers.
meta import NavierStokes.Nonuniqueness.Exact.OddPrograms.BudgetPrograms -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizes -- shake: keep

/-!
# The masses of the data rows and of the series of field `14`

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs the coefficients in `β` of the rows of a residual table by bands of the frequency. The
bound is a sum of absolute values of the stored coefficients of a field with the weights of its
mode families and the sizes of the angular rows. Which numbers are these sums for field `14`?

## The idea

For each pair of a source and a family of angular rows that a series reads, the mass of a data
row is the sum over the 150 columns of the absolute value of its slot times the stored size of
the angular row of the column. Lean computes the table of the masses of the rows when the module
is elaborated (`nat_literal%`), and the kernel compares every row of the table with the mass of
the row (`massTableCheck`). From the stored tables Lean computes the masses of the 24 series in
the 11 bands of width 64 the same way, and the kernel compares every one with its sum over the
stored tables (`seriesMassCheck`). The stored numbers are data; the checks are what is proved.
In this folder the masses of the series are in `DataSeriesMasses14.lean`.

## Main results

* `massTable14R0` to `massTable14R5`, `massTable14S6` to `massTable14S9`, `massTable14P10`,
  `massTable14P12` (one example each, field `14`): the stored tables, with the kernel checks
  `…_check`.
* `massTables14`, `massTables14_radial`, `massTables14_swirl`, `massTables14_pressure`: the
  tables by source and family, with their checks.

## Relations

`massTable`, `massTableCheck`, `fieldMass`, `tableMass`, `seriesMassRow`, `seriesMassCheck`,
`budgetSeries` (`Exact/OddPrograms/BudgetPrograms.lean`); the sizes `oddColumnSize` of the
angular rows (`ColumnSizes.lean`); the data rows (`DataRows.lean`). What the checks give for the
budgets of the leaves is in `Exact/OddPrograms/BandMass.lean`.

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `0` of angular rows,
in slots of 256 bits. -/
def massTable14R0 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 0))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `0` is at most its
stored number: a kernel check. -/
theorem massTable14R0_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 0)
      massTable14R0 = true := by
  cega

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `1` of angular rows,
in slots of 256 bits. -/
def massTable14R1 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 1))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `1` is at most its
stored number: a kernel check. -/
theorem massTable14R1_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 1)
      massTable14R1 = true := by
  cega

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `2` of angular rows,
in slots of 256 bits. -/
def massTable14R2 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 2))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `2` is at most its
stored number: a kernel check. -/
theorem massTable14R2_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 2)
      massTable14R2 = true := by
  cega

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `3` of angular rows,
in slots of 256 bits. -/
def massTable14R3 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 3))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `3` is at most its
stored number: a kernel check. -/
theorem massTable14R3_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 3)
      massTable14R3 = true := by
  cega

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `4` of angular rows,
in slots of 256 bits. -/
def massTable14R4 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 4))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `4` is at most its
stored number: a kernel check. -/
theorem massTable14R4_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 4)
      massTable14R4 = true := by
  cega

/-- The masses of the 600 radial rows of field `14` for the sizes of the family `5` of angular rows,
in slots of 256 bits. -/
def massTable14R5 : ℕ :=
  nat_literal% (massTable 256 600
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 5))

/-- Every one of the 600 masses of the radial rows of field `14` for the family `5` is at most its
stored number: a kernel check. -/
theorem massTable14R5_check :
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 5)
      massTable14R5 = true := by
  cega

/-- The masses of the 300 swirl rows of field `14` for the sizes of the family `6` of angular rows,
in slots of 256 bits. -/
def massTable14S6 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 6))

/-- Every one of the 300 masses of the swirl rows of field `14` for the family `6` is at most its
stored number: a kernel check. -/
theorem massTable14S6_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 6)
      massTable14S6 = true := by
  cega

/-- The masses of the 300 swirl rows of field `14` for the sizes of the family `7` of angular rows,
in slots of 256 bits. -/
def massTable14S7 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 7))

/-- Every one of the 300 masses of the swirl rows of field `14` for the family `7` is at most its
stored number: a kernel check. -/
theorem massTable14S7_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 7)
      massTable14S7 = true := by
  cega

/-- The masses of the 300 swirl rows of field `14` for the sizes of the family `8` of angular rows,
in slots of 256 bits. -/
def massTable14S8 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 8))

/-- Every one of the 300 masses of the swirl rows of field `14` for the family `8` is at most its
stored number: a kernel check. -/
theorem massTable14S8_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 8)
      massTable14S8 = true := by
  cega

/-- The masses of the 300 swirl rows of field `14` for the sizes of the family `9` of angular rows,
in slots of 256 bits. -/
def massTable14S9 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 9))

/-- Every one of the 300 masses of the swirl rows of field `14` for the family `9` is at most its
stored number: a kernel check. -/
theorem massTable14S9_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 9)
      massTable14S9 = true := by
  cega

/-- The masses of the 300 pressure rows of field `14` for the sizes of the family `10` of angular
rows, in slots of 256 bits. -/
def massTable14P10 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 3 10))

/-- Every one of the 300 masses of the pressure rows of field `14` for the family `10` is at most
its stored number: a kernel check. -/
theorem massTable14P10_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 3 10)
      massTable14P10 = true := by
  cega

/-- The masses of the 300 pressure rows of field `14` for the sizes of the family `12` of angular
rows, in slots of 256 bits. -/
def massTable14P12 : ℕ :=
  nat_literal% (massTable 256 300
    (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 3 12))

/-- Every one of the 300 masses of the pressure rows of field `14` for the family `12` is at most
its stored number: a kernel check. -/
theorem massTable14P12_check :
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 3 12)
      massTable14P12 = true := by
  cega

/-- The stored tables of field `14` by source and family: the radial tables of the families `0` to
`5` for the radial and the polar source, which read the same rows, the swirl tables of the families
`6` to `9`, the pressure tables of the families `10` and `12`. -/
def massTables14 (c f : ℕ) : ℕ :=
  cond (Nat.blt c 2)
    (List.getD [massTable14R0, massTable14R1, massTable14R2,
    massTable14R3, massTable14R4, massTable14R5] f 0)
    (cond (Nat.beq c 2)
      (List.getD [massTable14S6, massTable14S7, massTable14S8,
        massTable14S9] (Nat.sub f 6) 0)
      (cond (Nat.beq f 10) massTable14P10 (cond (Nat.beq f 12) massTable14P12 0)))

/-- The six tables of the radial rows of field `14` pass their checks. -/
theorem massTables14_radial : ∀ f < 6,
    massTableCheck 256 600
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 0 f)
      (massTables14 0 f) = true := by
  intro f hf
  interval_cases f
  exacts [massTable14R0_check, massTable14R1_check, massTable14R2_check,
    massTable14R3_check, massTable14R4_check, massTable14R5_check]

/-- The four tables of the swirl rows of field `14` pass their checks. -/
theorem massTables14_swirl : ∀ f, 6 ≤ f → f ≤ 9 →
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 2 f)
      (massTables14 2 f) = true := by
  intro f h6 h9
  interval_cases f
  exacts [massTable14S6_check, massTable14S7_check,
    massTable14S8_check, massTable14S9_check]

/-- The two tables of the pressure rows of field `14` pass their checks. -/
theorem massTables14_pressure : ∀ f, f = 10 ∨ f = 12 →
    massTableCheck 256 300
      (fieldMass 224 300 (rad 14) (sw 14) (pr 14) oddColumnSize 3 f)
      (massTables14 3 f) = true := by
  rintro f (rfl | rfl)
  exacts [massTable14P10_check, massTable14P12_check]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
