/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests163

/-!
# The rows 1368 to 1375 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1368` to `1375` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1368` to `test1375` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests171_spec` (one example): `rowTest j` passes for the rows `1368` to `1375`.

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

/-- The test of the row `1368` passes on the stored numbers of the rows `1367`, `1368`, `1369`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1368 : outerTest entries1367 entries1368 entries1369 = true := by
  cega

/-- The test of the row `1369` passes on the stored numbers of the rows `1368`, `1369`, `1370`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1369 : outerTest entries1368 entries1369 entries1370 = true := by
  cega

/-- The test of the row `1370` passes on the stored numbers of the rows `1369`, `1370`, `1371`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1370 : outerTest entries1369 entries1370 entries1371 = true := by
  cega

/-- The test of the row `1371` passes on the stored numbers of the rows `1370`, `1371`, `1372`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1371 : outerTest entries1370 entries1371 entries1372 = true := by
  cega

/-- The test of the row `1372` passes on the stored numbers of the rows `1371`, `1372`, `1373`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1372 : outerTest entries1371 entries1372 entries1373 = true := by
  cega

/-- The test of the row `1373` passes on the stored numbers of the rows `1372`, `1373`, `1374`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1373 : outerTest entries1372 entries1373 entries1374 = true := by
  cega

/-- The test of the row `1374` passes on the stored numbers of the rows `1373`, `1374`, `1375`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1374 : outerTest entries1373 entries1374 entries1375 = true := by
  cega

/-- The test of the row `1375` passes on the stored numbers of the rows `1374`, `1375`, `1376`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1375 : outerTest entries1374 entries1375 entries1376 = true := by
  cega

/-- The test `rowTest j` passes for `1368 ≤ j ≤ 1375`. -/
theorem tests171_spec (j : ℕ) (ha : 1368 ≤ j) (hb : j ≤ 1375) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1367_eq
      entries1368_eq entries1369_eq test1368
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1368_eq
      entries1369_eq entries1370_eq test1369
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1369_eq
      entries1370_eq entries1371_eq test1370
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1370_eq
      entries1371_eq entries1372_eq test1371
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1371_eq
      entries1372_eq entries1373_eq test1372
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1372_eq
      entries1373_eq entries1374_eq test1373
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1373_eq
      entries1374_eq entries1375_eq test1374
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1374_eq
      entries1375_eq entries1376_eq test1375

end NavierStokes.Nonuniqueness.Exact.November.Strain
