/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests159

/-!
# The rows 1336 to 1343 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1336` to `1343` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1336` to `test1343` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests167_spec` (one example): `rowTest j` passes for the rows `1336` to `1343`.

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

/-- The test of the row `1336` passes on the stored numbers of the rows `1335`, `1336`, `1337`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1336 : outerTest entries1335 entries1336 entries1337 = true := by
  cega

/-- The test of the row `1337` passes on the stored numbers of the rows `1336`, `1337`, `1338`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1337 : outerTest entries1336 entries1337 entries1338 = true := by
  cega

/-- The test of the row `1338` passes on the stored numbers of the rows `1337`, `1338`, `1339`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1338 : outerTest entries1337 entries1338 entries1339 = true := by
  cega

/-- The test of the row `1339` passes on the stored numbers of the rows `1338`, `1339`, `1340`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1339 : outerTest entries1338 entries1339 entries1340 = true := by
  cega

/-- The test of the row `1340` passes on the stored numbers of the rows `1339`, `1340`, `1341`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1340 : outerTest entries1339 entries1340 entries1341 = true := by
  cega

/-- The test of the row `1341` passes on the stored numbers of the rows `1340`, `1341`, `1342`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1341 : outerTest entries1340 entries1341 entries1342 = true := by
  cega

/-- The test of the row `1342` passes on the stored numbers of the rows `1341`, `1342`, `1343`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1342 : outerTest entries1341 entries1342 entries1343 = true := by
  cega

/-- The test of the row `1343` passes on the stored numbers of the rows `1342`, `1343`, `1344`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1343 : outerTest entries1342 entries1343 entries1344 = true := by
  cega

/-- The test `rowTest j` passes for `1336 ≤ j ≤ 1343`. -/
theorem tests167_spec (j : ℕ) (ha : 1336 ≤ j) (hb : j ≤ 1343) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1335_eq
      entries1336_eq entries1337_eq test1336
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1336_eq
      entries1337_eq entries1338_eq test1337
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1337_eq
      entries1338_eq entries1339_eq test1338
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1338_eq
      entries1339_eq entries1340_eq test1339
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1339_eq
      entries1340_eq entries1341_eq test1340
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1340_eq
      entries1341_eq entries1342_eq test1341
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1341_eq
      entries1342_eq entries1343_eq test1342
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1342_eq
      entries1343_eq entries1344_eq test1343

end NavierStokes.Nonuniqueness.Exact.November.Strain
