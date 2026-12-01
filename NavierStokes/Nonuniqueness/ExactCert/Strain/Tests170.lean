/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests162

/-!
# The rows 1360 to 1367 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1360` to `1367` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1360` to `test1367` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests170_spec` (one example): `rowTest j` passes for the rows `1360` to `1367`.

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

/-- The test of the row `1360` passes on the stored numbers of the rows `1359`, `1360`, `1361`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1360 : outerTest entries1359 entries1360 entries1361 = true := by
  cega

/-- The test of the row `1361` passes on the stored numbers of the rows `1360`, `1361`, `1362`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1361 : outerTest entries1360 entries1361 entries1362 = true := by
  cega

/-- The test of the row `1362` passes on the stored numbers of the rows `1361`, `1362`, `1363`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1362 : outerTest entries1361 entries1362 entries1363 = true := by
  cega

/-- The test of the row `1363` passes on the stored numbers of the rows `1362`, `1363`, `1364`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1363 : outerTest entries1362 entries1363 entries1364 = true := by
  cega

/-- The test of the row `1364` passes on the stored numbers of the rows `1363`, `1364`, `1365`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1364 : outerTest entries1363 entries1364 entries1365 = true := by
  cega

/-- The test of the row `1365` passes on the stored numbers of the rows `1364`, `1365`, `1366`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1365 : outerTest entries1364 entries1365 entries1366 = true := by
  cega

/-- The test of the row `1366` passes on the stored numbers of the rows `1365`, `1366`, `1367`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1366 : outerTest entries1365 entries1366 entries1367 = true := by
  cega

/-- The test of the row `1367` passes on the stored numbers of the rows `1366`, `1367`, `1368`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1367 : outerTest entries1366 entries1367 entries1368 = true := by
  cega

/-- The test `rowTest j` passes for `1360 ≤ j ≤ 1367`. -/
theorem tests170_spec (j : ℕ) (ha : 1360 ≤ j) (hb : j ≤ 1367) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1359_eq
      entries1360_eq entries1361_eq test1360
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1360_eq
      entries1361_eq entries1362_eq test1361
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1361_eq
      entries1362_eq entries1363_eq test1362
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1362_eq
      entries1363_eq entries1364_eq test1363
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1363_eq
      entries1364_eq entries1365_eq test1364
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1364_eq
      entries1365_eq entries1366_eq test1365
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1365_eq
      entries1366_eq entries1367_eq test1366
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1366_eq
      entries1367_eq entries1368_eq test1367

end NavierStokes.Nonuniqueness.Exact.November.Strain
