/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses03
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses04
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses05
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses06
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses07
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses08
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses09
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses10
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses11
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses12
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses13
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses14
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses15
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses16
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses17
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses18
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses19
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses20
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses21
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses22
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses23
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSeriesMasses24
import Mathlib.Tactic.IntervalCases

/-!
# The masses of the data rows and of the series of the November odd inverse fields

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs the coefficients in `β` of the rows of a residual table by bands of the frequency. The
bound is a sum of absolute values of the stored coefficients of a field with the weights of its
mode families and the sizes of the angular rows. Which numbers are these sums for the November
odd inverse fields?

## The idea

For each pair of a source and a family of angular rows that a series reads, the mass of a data
row is the sum over the 150 columns of the absolute value of its slot times the stored size of
the angular row of the column. Lean computes the table of the masses of the rows when the module
is elaborated (`nat_literal%`), and the kernel compares every row of the table with the mass of
the row (`massTableCheck`). From the stored tables Lean computes the masses of the 24 series in
the 11 bands of width 64 the same way, and the kernel compares every one with its sum over the
stored tables (`seriesMassCheck`). The stored numbers are data; the checks are what is proved.
In this folder the stored numbers of a field are in `DataMasses‹j›.lean` and
`DataSeriesMasses‹j›.lean`.

## Main results

* `massTables j c f`, `seriesMasses j`: the stored numbers of the field `j < 25`.
* `massTables_radial`, `massTables_swirl`, `massTables_pressure`, `seriesMasses_check`: the
  kernel checks of `DataMasses‹j›.lean` and `DataSeriesMasses‹j›.lean` for every field.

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

/-- The stored tables of the field `j < 25` by source and family; no table past the last field. -/
def massTables (j c f : ℕ) : ℕ :=
  List.getD [massTables00, massTables01, massTables02, massTables03, massTables04,
    massTables05, massTables06, massTables07, massTables08, massTables09,
    massTables10, massTables11, massTables12, massTables13, massTables14,
    massTables15, massTables16, massTables17, massTables18, massTables19,
    massTables20, massTables21, massTables22, massTables23, massTables24] j
    (fun _ _ ↦ 0) c f

/-- The stored masses of the series of the field `j < 25`; `0` past the last field. -/
def seriesMasses (j : ℕ) : ℕ :=
  List.getD [seriesMasses00, seriesMasses01, seriesMasses02, seriesMasses03, seriesMasses04,
    seriesMasses05, seriesMasses06, seriesMasses07, seriesMasses08, seriesMasses09,
    seriesMasses10, seriesMasses11, seriesMasses12, seriesMasses13, seriesMasses14,
    seriesMasses15, seriesMasses16, seriesMasses17, seriesMasses18, seriesMasses19,
    seriesMasses20, seriesMasses21, seriesMasses22, seriesMasses23, seriesMasses24] j 0

/-- The six tables of the radial rows of every field pass their checks: the kernel checks of the 25
fields. -/
theorem massTables_radial : ∀ j < 25, ∀ f < 6,
    massTableCheck 256 600
      (fieldMass 224 300 (rad j) (sw j) (pr j) oddColumnSize 0 f)
      (massTables j 0 f) = true := by
  intro j hj
  interval_cases j
  exacts [massTables00_radial, massTables01_radial, massTables02_radial, massTables03_radial,
    massTables04_radial, massTables05_radial, massTables06_radial, massTables07_radial,
    massTables08_radial, massTables09_radial, massTables10_radial, massTables11_radial,
    massTables12_radial, massTables13_radial, massTables14_radial, massTables15_radial,
    massTables16_radial, massTables17_radial, massTables18_radial, massTables19_radial,
    massTables20_radial, massTables21_radial, massTables22_radial, massTables23_radial,
    massTables24_radial]

/-- The four tables of the swirl rows of every field pass their checks: the kernel checks of the 25
fields. -/
theorem massTables_swirl : ∀ j < 25, ∀ f, 6 ≤ f → f ≤ 9 →
    massTableCheck 256 300
      (fieldMass 224 300 (rad j) (sw j) (pr j) oddColumnSize 2 f)
      (massTables j 2 f) = true := by
  intro j hj
  interval_cases j
  exacts [massTables00_swirl, massTables01_swirl, massTables02_swirl, massTables03_swirl,
    massTables04_swirl, massTables05_swirl, massTables06_swirl, massTables07_swirl,
    massTables08_swirl, massTables09_swirl, massTables10_swirl, massTables11_swirl,
    massTables12_swirl, massTables13_swirl, massTables14_swirl, massTables15_swirl,
    massTables16_swirl, massTables17_swirl, massTables18_swirl, massTables19_swirl,
    massTables20_swirl, massTables21_swirl, massTables22_swirl, massTables23_swirl,
    massTables24_swirl]

/-- The two tables of the pressure rows of every field pass their checks: the kernel checks of the
25 fields. -/
theorem massTables_pressure : ∀ j < 25, ∀ f, f = 10 ∨ f = 12 →
    massTableCheck 256 300
      (fieldMass 224 300 (rad j) (sw j) (pr j) oddColumnSize 3 f)
      (massTables j 3 f) = true := by
  intro j hj
  interval_cases j
  exacts [massTables00_pressure, massTables01_pressure, massTables02_pressure,
    massTables03_pressure, massTables04_pressure, massTables05_pressure,
    massTables06_pressure, massTables07_pressure, massTables08_pressure,
    massTables09_pressure, massTables10_pressure, massTables11_pressure,
    massTables12_pressure, massTables13_pressure, massTables14_pressure,
    massTables15_pressure, massTables16_pressure, massTables17_pressure,
    massTables18_pressure, massTables19_pressure, massTables20_pressure,
    massTables21_pressure, massTables22_pressure, massTables23_pressure,
    massTables24_pressure]

/-- Every mass of a series of every field in a band is at most its stored number: the kernel checks
of the 25 fields. -/
theorem seriesMasses_check : ∀ j < 25,
    seriesMassCheck 64 11 300 (tableMass 256 (massTables j))
      (seriesMasses j) = true := by
  intro j hj
  interval_cases j
  exacts [seriesMasses00_check, seriesMasses01_check, seriesMasses02_check,
    seriesMasses03_check, seriesMasses04_check, seriesMasses05_check,
    seriesMasses06_check, seriesMasses07_check, seriesMasses08_check,
    seriesMasses09_check, seriesMasses10_check, seriesMasses11_check,
    seriesMasses12_check, seriesMasses13_check, seriesMasses14_check,
    seriesMasses15_check, seriesMasses16_check, seriesMasses17_check,
    seriesMasses18_check, seriesMasses19_check, seriesMasses20_check,
    seriesMasses21_check, seriesMasses22_check, seriesMasses23_check,
    seriesMasses24_check]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
