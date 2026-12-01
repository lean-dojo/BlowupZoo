/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests164

/-!
# The rows 1376 to 1383 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1376` to `1383` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1376` to `test1383` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests172_spec` (one example): `rowTest j` passes for the rows `1376` to `1383`.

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

/-- The test of the row `1376` passes on the stored numbers of the rows `1375`, `1376`, `1377`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1376 : outerTest entries1375 entries1376 entries1377 = true := by
  cega

/-- The test of the row `1377` passes on the stored numbers of the rows `1376`, `1377`, `1378`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1377 : outerTest entries1376 entries1377 entries1378 = true := by
  cega

/-- The test of the row `1378` passes on the stored numbers of the rows `1377`, `1378`, `1379`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1378 : outerTest entries1377 entries1378 entries1379 = true := by
  cega

/-- The test of the row `1379` passes on the stored numbers of the rows `1378`, `1379`, `1380`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1379 : outerTest entries1378 entries1379 entries1380 = true := by
  cega

/-- The test of the row `1380` passes on the stored numbers of the rows `1379`, `1380`, `1381`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1380 : outerTest entries1379 entries1380 entries1381 = true := by
  cega

/-- The test of the row `1381` passes on the stored numbers of the rows `1380`, `1381`, `1382`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1381 : outerTest entries1380 entries1381 entries1382 = true := by
  cega

/-- The test of the row `1382` passes on the stored numbers of the rows `1381`, `1382`, `1383`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1382 : outerTest entries1381 entries1382 entries1383 = true := by
  cega

/-- The test of the row `1383` passes on the stored numbers of the rows `1382`, `1383`, `1384`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1383 : outerTest entries1382 entries1383 entries1384 = true := by
  cega

/-- The test `rowTest j` passes for `1376 ≤ j ≤ 1383`. -/
theorem tests172_spec (j : ℕ) (ha : 1376 ≤ j) (hb : j ≤ 1383) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1375_eq
      entries1376_eq entries1377_eq test1376
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1376_eq
      entries1377_eq entries1378_eq test1377
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1377_eq
      entries1378_eq entries1379_eq test1378
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1378_eq
      entries1379_eq entries1380_eq test1379
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1379_eq
      entries1380_eq entries1381_eq test1380
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1380_eq
      entries1381_eq entries1382_eq test1381
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1381_eq
      entries1382_eq entries1383_eq test1382
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1382_eq
      entries1383_eq entries1384_eq test1383

end NavierStokes.Nonuniqueness.Exact.November.Strain
