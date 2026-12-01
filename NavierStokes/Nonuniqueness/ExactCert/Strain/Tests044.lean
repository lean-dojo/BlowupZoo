/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests036

/-!
# The rows 352 to 359 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `352` to `359` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0352` to `test0359` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests044_spec` (one example): `rowTest j` passes for the rows `352` to `359`.

## Relations

The tests are `innerTest` and `outerTest` of `Strain/Nodes.lean`, and the stored numbers are
those of the `Entries` modules. `Rows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The test of the row `352` passes on the stored numbers of the rows `351`, `352`, `353`:
the guard and the second differences. -/
theorem test0352 : innerTest entries0351 entries0352 entries0353 = true := by
  cega

/-- The test of the row `353` passes on the stored numbers of the rows `352`, `353`, `354`:
the guard and the second differences. -/
theorem test0353 : innerTest entries0352 entries0353 entries0354 = true := by
  cega

/-- The test of the row `354` passes on the stored numbers of the rows `353`, `354`, `355`:
the guard and the second differences. -/
theorem test0354 : innerTest entries0353 entries0354 entries0355 = true := by
  cega

/-- The test of the row `355` passes on the stored numbers of the rows `354`, `355`, `356`:
the guard and the second differences. -/
theorem test0355 : innerTest entries0354 entries0355 entries0356 = true := by
  cega

/-- The test of the row `356` passes on the stored numbers of the rows `355`, `356`, `357`:
the guard and the second differences. -/
theorem test0356 : innerTest entries0355 entries0356 entries0357 = true := by
  cega

/-- The test of the row `357` passes on the stored numbers of the rows `356`, `357`, `358`:
the guard and the second differences. -/
theorem test0357 : innerTest entries0356 entries0357 entries0358 = true := by
  cega

/-- The test of the row `358` passes on the stored numbers of the rows `357`, `358`, `359`:
the guard and the second differences. -/
theorem test0358 : innerTest entries0357 entries0358 entries0359 = true := by
  cega

/-- The test of the row `359` passes on the stored numbers of the rows `358`, `359`, `360`:
the guard and the second differences. -/
theorem test0359 : innerTest entries0358 entries0359 entries0360 = true := by
  cega

/-- The test `rowTest j` passes for `352 ≤ j ≤ 359`. -/
theorem tests044_spec (j : ℕ) (ha : 352 ≤ j) (hb : j ≤ 359) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0351_eq
      entries0352_eq entries0353_eq test0352
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0352_eq
      entries0353_eq entries0354_eq test0353
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0353_eq
      entries0354_eq entries0355_eq test0354
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0354_eq
      entries0355_eq entries0356_eq test0355
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0355_eq
      entries0356_eq entries0357_eq test0356
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0356_eq
      entries0357_eq entries0358_eq test0357
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0357_eq
      entries0358_eq entries0359_eq test0358
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0358_eq
      entries0359_eq entries0360_eq test0359

end NavierStokes.Nonuniqueness.Exact.November.Strain
