/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests028

/-!
# The rows 288 to 295 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `288` to `295` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0288` to `test0295` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests036_spec` (one example): `rowTest j` passes for the rows `288` to `295`.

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

/-- The test of the row `288` passes on the stored numbers of the rows `287`, `288`, `289`:
the guard and the second differences. -/
theorem test0288 : innerTest entries0287 entries0288 entries0289 = true := by
  cega

/-- The test of the row `289` passes on the stored numbers of the rows `288`, `289`, `290`:
the guard and the second differences. -/
theorem test0289 : innerTest entries0288 entries0289 entries0290 = true := by
  cega

/-- The test of the row `290` passes on the stored numbers of the rows `289`, `290`, `291`:
the guard and the second differences. -/
theorem test0290 : innerTest entries0289 entries0290 entries0291 = true := by
  cega

/-- The test of the row `291` passes on the stored numbers of the rows `290`, `291`, `292`:
the guard and the second differences. -/
theorem test0291 : innerTest entries0290 entries0291 entries0292 = true := by
  cega

/-- The test of the row `292` passes on the stored numbers of the rows `291`, `292`, `293`:
the guard and the second differences. -/
theorem test0292 : innerTest entries0291 entries0292 entries0293 = true := by
  cega

/-- The test of the row `293` passes on the stored numbers of the rows `292`, `293`, `294`:
the guard and the second differences. -/
theorem test0293 : innerTest entries0292 entries0293 entries0294 = true := by
  cega

/-- The test of the row `294` passes on the stored numbers of the rows `293`, `294`, `295`:
the guard and the second differences. -/
theorem test0294 : innerTest entries0293 entries0294 entries0295 = true := by
  cega

/-- The test of the row `295` passes on the stored numbers of the rows `294`, `295`, `296`:
the guard and the second differences. -/
theorem test0295 : innerTest entries0294 entries0295 entries0296 = true := by
  cega

/-- The test `rowTest j` passes for `288 ≤ j ≤ 295`. -/
theorem tests036_spec (j : ℕ) (ha : 288 ≤ j) (hb : j ≤ 295) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0287_eq
      entries0288_eq entries0289_eq test0288
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0288_eq
      entries0289_eq entries0290_eq test0289
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0289_eq
      entries0290_eq entries0291_eq test0290
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0290_eq
      entries0291_eq entries0292_eq test0291
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0291_eq
      entries0292_eq entries0293_eq test0292
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0292_eq
      entries0293_eq entries0294_eq test0293
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0293_eq
      entries0294_eq entries0295_eq test0294
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0294_eq
      entries0295_eq entries0296_eq test0295

end NavierStokes.Nonuniqueness.Exact.November.Strain
