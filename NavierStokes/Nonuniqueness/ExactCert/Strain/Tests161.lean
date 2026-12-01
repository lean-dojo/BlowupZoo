/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests153

/-!
# The rows 1288 to 1295 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1288` to `1295` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1288` to `test1295` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests161_spec` (one example): `rowTest j` passes for the rows `1288` to `1295`.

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

/-- The test of the row `1288` passes on the stored numbers of the rows `1287`, `1288`, `1289`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1288 : outerTest entries1287 entries1288 entries1289 = true := by
  cega

/-- The test of the row `1289` passes on the stored numbers of the rows `1288`, `1289`, `1290`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1289 : outerTest entries1288 entries1289 entries1290 = true := by
  cega

/-- The test of the row `1290` passes on the stored numbers of the rows `1289`, `1290`, `1291`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1290 : outerTest entries1289 entries1290 entries1291 = true := by
  cega

/-- The test of the row `1291` passes on the stored numbers of the rows `1290`, `1291`, `1292`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1291 : outerTest entries1290 entries1291 entries1292 = true := by
  cega

/-- The test of the row `1292` passes on the stored numbers of the rows `1291`, `1292`, `1293`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1292 : outerTest entries1291 entries1292 entries1293 = true := by
  cega

/-- The test of the row `1293` passes on the stored numbers of the rows `1292`, `1293`, `1294`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1293 : outerTest entries1292 entries1293 entries1294 = true := by
  cega

/-- The test of the row `1294` passes on the stored numbers of the rows `1293`, `1294`, `1295`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1294 : outerTest entries1293 entries1294 entries1295 = true := by
  cega

/-- The test of the row `1295` passes on the stored numbers of the rows `1294`, `1295`, `1296`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1295 : outerTest entries1294 entries1295 entries1296 = true := by
  cega

/-- The test `rowTest j` passes for `1288 ≤ j ≤ 1295`. -/
theorem tests161_spec (j : ℕ) (ha : 1288 ≤ j) (hb : j ≤ 1295) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1287_eq
      entries1288_eq entries1289_eq test1288
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1288_eq
      entries1289_eq entries1290_eq test1289
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1289_eq
      entries1290_eq entries1291_eq test1290
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1290_eq
      entries1291_eq entries1292_eq test1291
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1291_eq
      entries1292_eq entries1293_eq test1292
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1292_eq
      entries1293_eq entries1294_eq test1293
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1293_eq
      entries1294_eq entries1295_eq test1294
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1294_eq
      entries1295_eq entries1296_eq test1295

end NavierStokes.Nonuniqueness.Exact.November.Strain
