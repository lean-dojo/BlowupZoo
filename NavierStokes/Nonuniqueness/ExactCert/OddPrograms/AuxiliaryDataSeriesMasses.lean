/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataMasses

-- Compiled producers used by nat_literal% while elaborating the stored numbers.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataMasses -- shake: keep

/-!
# The masses of the data rows and of the series of the trial

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs the coefficients in `β` of the rows of a residual table by bands of the frequency. The
bound is a sum of absolute values of the stored coefficients of a field with the weights of its
mode families and the sizes of the angular rows. Which numbers are these sums for the trial?

## The idea

For each pair of a source and a family of angular rows that a series reads, the mass of a data
row is the sum over the 150 columns of the absolute value of its slot times the stored size of
the angular row of the column. Lean computes the table of the masses of the rows when the module
is elaborated (`nat_literal%`), and the kernel compares every row of the table with the mass of
the row (`massTableCheck`). From the stored tables Lean computes the masses of the 24 series in
the 11 bands of width 64 the same way, and the kernel compares every one with its sum over the
stored tables (`seriesMassCheck`). The stored numbers are data; the checks are what is proved.
In this folder the tables of the masses of the rows are in `AuxiliaryDataMasses.lean`.

## Main results

* `auxiliarySeriesMasses`, `auxiliarySeriesMasses_check` (one example, the trial): the stored
  masses of the series and their kernel check.

## Relations

`massTable`, `massTableCheck`, `fieldMass`, `tableMass`, `seriesMassRow`, `seriesMassCheck`,
`budgetSeries` (`Exact/OddPrograms/BudgetPrograms.lean`); the sizes `oddColumnSize` of the
angular rows (`ColumnSizes.lean`); the data rows (`AuxiliaryDataRows.lean`). What the checks
give for the budgets of the leaves is in `Exact/OddPrograms/BandMass.lean`.

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- The masses of the 24 series of the trial in the 11 bands of width 64, from its stored tables, in
slots of 320 bits. -/
def auxiliarySeriesMasses : ℕ :=
  nat_literal% (seriesMassRow 64 11 300 (tableMass 256 auxiliaryMassTables))

/-- Every mass of a series of the trial in a band is at most its stored number: a kernel check. -/
theorem auxiliarySeriesMasses_check :
    seriesMassCheck 64 11 300 (tableMass 256 auxiliaryMassTables) auxiliarySeriesMasses =
      true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
