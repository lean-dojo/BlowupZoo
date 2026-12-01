/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests154

/-!
# The rows 1296 to 1303 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1296` to `1303` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1296` to `test1303` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests162_spec` (one example): `rowTest j` passes for the rows `1296` to `1303`.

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

/-- The test of the row `1296` passes on the stored numbers of the rows `1295`, `1296`, `1297`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1296 : outerTest entries1295 entries1296 entries1297 = true := by
  cega

/-- The test of the row `1297` passes on the stored numbers of the rows `1296`, `1297`, `1298`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1297 : outerTest entries1296 entries1297 entries1298 = true := by
  cega

/-- The test of the row `1298` passes on the stored numbers of the rows `1297`, `1298`, `1299`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1298 : outerTest entries1297 entries1298 entries1299 = true := by
  cega

/-- The test of the row `1299` passes on the stored numbers of the rows `1298`, `1299`, `1300`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1299 : outerTest entries1298 entries1299 entries1300 = true := by
  cega

/-- The test of the row `1300` passes on the stored numbers of the rows `1299`, `1300`, `1301`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1300 : outerTest entries1299 entries1300 entries1301 = true := by
  cega

/-- The test of the row `1301` passes on the stored numbers of the rows `1300`, `1301`, `1302`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1301 : outerTest entries1300 entries1301 entries1302 = true := by
  cega

/-- The test of the row `1302` passes on the stored numbers of the rows `1301`, `1302`, `1303`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1302 : outerTest entries1301 entries1302 entries1303 = true := by
  cega

/-- The test of the row `1303` passes on the stored numbers of the rows `1302`, `1303`, `1304`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1303 : outerTest entries1302 entries1303 entries1304 = true := by
  cega

/-- The test `rowTest j` passes for `1296 ≤ j ≤ 1303`. -/
theorem tests162_spec (j : ℕ) (ha : 1296 ≤ j) (hb : j ≤ 1303) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1295_eq
      entries1296_eq entries1297_eq test1296
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1296_eq
      entries1297_eq entries1298_eq test1297
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1297_eq
      entries1298_eq entries1299_eq test1298
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1298_eq
      entries1299_eq entries1300_eq test1299
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1299_eq
      entries1300_eq entries1301_eq test1300
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1300_eq
      entries1301_eq entries1302_eq test1301
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1301_eq
      entries1302_eq entries1303_eq test1302
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1302_eq
      entries1303_eq entries1304_eq test1303

end NavierStokes.Nonuniqueness.Exact.November.Strain
