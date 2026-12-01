/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests158

/-!
# The rows 1328 to 1335 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1328` to `1335` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1328` to `test1335` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests166_spec` (one example): `rowTest j` passes for the rows `1328` to `1335`.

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

/-- The test of the row `1328` passes on the stored numbers of the rows `1327`, `1328`, `1329`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1328 : outerTest entries1327 entries1328 entries1329 = true := by
  cega

/-- The test of the row `1329` passes on the stored numbers of the rows `1328`, `1329`, `1330`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1329 : outerTest entries1328 entries1329 entries1330 = true := by
  cega

/-- The test of the row `1330` passes on the stored numbers of the rows `1329`, `1330`, `1331`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1330 : outerTest entries1329 entries1330 entries1331 = true := by
  cega

/-- The test of the row `1331` passes on the stored numbers of the rows `1330`, `1331`, `1332`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1331 : outerTest entries1330 entries1331 entries1332 = true := by
  cega

/-- The test of the row `1332` passes on the stored numbers of the rows `1331`, `1332`, `1333`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1332 : outerTest entries1331 entries1332 entries1333 = true := by
  cega

/-- The test of the row `1333` passes on the stored numbers of the rows `1332`, `1333`, `1334`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1333 : outerTest entries1332 entries1333 entries1334 = true := by
  cega

/-- The test of the row `1334` passes on the stored numbers of the rows `1333`, `1334`, `1335`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1334 : outerTest entries1333 entries1334 entries1335 = true := by
  cega

/-- The test of the row `1335` passes on the stored numbers of the rows `1334`, `1335`, `1336`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1335 : outerTest entries1334 entries1335 entries1336 = true := by
  cega

/-- The test `rowTest j` passes for `1328 ≤ j ≤ 1335`. -/
theorem tests166_spec (j : ℕ) (ha : 1328 ≤ j) (hb : j ≤ 1335) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1327_eq
      entries1328_eq entries1329_eq test1328
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1328_eq
      entries1329_eq entries1330_eq test1329
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1329_eq
      entries1330_eq entries1331_eq test1330
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1330_eq
      entries1331_eq entries1332_eq test1331
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1331_eq
      entries1332_eq entries1333_eq test1332
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1332_eq
      entries1333_eq entries1334_eq test1333
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1333_eq
      entries1334_eq entries1335_eq test1334
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1334_eq
      entries1335_eq entries1336_eq test1335

end NavierStokes.Nonuniqueness.Exact.November.Strain
