/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests166

/-!
# The rows 1392 to 1399 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1392` to `1399` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1392` to `test1399` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests174_spec` (one example): `rowTest j` passes for the rows `1392` to `1399`.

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

/-- The test of the row `1392` passes on the stored numbers of the rows `1391`, `1392`, `1393`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1392 : outerTest entries1391 entries1392 entries1393 = true := by
  cega

/-- The test of the row `1393` passes on the stored numbers of the rows `1392`, `1393`, `1394`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1393 : outerTest entries1392 entries1393 entries1394 = true := by
  cega

/-- The test of the row `1394` passes on the stored numbers of the rows `1393`, `1394`, `1395`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1394 : outerTest entries1393 entries1394 entries1395 = true := by
  cega

/-- The test of the row `1395` passes on the stored numbers of the rows `1394`, `1395`, `1396`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1395 : outerTest entries1394 entries1395 entries1396 = true := by
  cega

/-- The test of the row `1396` passes on the stored numbers of the rows `1395`, `1396`, `1397`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1396 : outerTest entries1395 entries1396 entries1397 = true := by
  cega

/-- The test of the row `1397` passes on the stored numbers of the rows `1396`, `1397`, `1398`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1397 : outerTest entries1396 entries1397 entries1398 = true := by
  cega

/-- The test of the row `1398` passes on the stored numbers of the rows `1397`, `1398`, `1399`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1398 : outerTest entries1397 entries1398 entries1399 = true := by
  cega

/-- The test of the row `1399` passes on the stored numbers of the rows `1398`, `1399`, `1400`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1399 : outerTest entries1398 entries1399 entries1400 = true := by
  cega

/-- The test `rowTest j` passes for `1392 ≤ j ≤ 1399`. -/
theorem tests174_spec (j : ℕ) (ha : 1392 ≤ j) (hb : j ≤ 1399) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1391_eq
      entries1392_eq entries1393_eq test1392
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1392_eq
      entries1393_eq entries1394_eq test1393
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1393_eq
      entries1394_eq entries1395_eq test1394
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1394_eq
      entries1395_eq entries1396_eq test1395
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1395_eq
      entries1396_eq entries1397_eq test1396
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1396_eq
      entries1397_eq entries1398_eq test1397
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1397_eq
      entries1398_eq entries1399_eq test1398
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1398_eq
      entries1399_eq entries1400_eq test1399

end NavierStokes.Nonuniqueness.Exact.November.Strain
