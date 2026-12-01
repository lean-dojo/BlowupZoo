/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests160

/-!
# The rows 1344 to 1351 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1344` to `1351` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1344` to `test1351` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests168_spec` (one example): `rowTest j` passes for the rows `1344` to `1351`.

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

/-- The test of the row `1344` passes on the stored numbers of the rows `1343`, `1344`, `1345`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1344 : outerTest entries1343 entries1344 entries1345 = true := by
  cega

/-- The test of the row `1345` passes on the stored numbers of the rows `1344`, `1345`, `1346`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1345 : outerTest entries1344 entries1345 entries1346 = true := by
  cega

/-- The test of the row `1346` passes on the stored numbers of the rows `1345`, `1346`, `1347`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1346 : outerTest entries1345 entries1346 entries1347 = true := by
  cega

/-- The test of the row `1347` passes on the stored numbers of the rows `1346`, `1347`, `1348`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1347 : outerTest entries1346 entries1347 entries1348 = true := by
  cega

/-- The test of the row `1348` passes on the stored numbers of the rows `1347`, `1348`, `1349`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1348 : outerTest entries1347 entries1348 entries1349 = true := by
  cega

/-- The test of the row `1349` passes on the stored numbers of the rows `1348`, `1349`, `1350`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1349 : outerTest entries1348 entries1349 entries1350 = true := by
  cega

/-- The test of the row `1350` passes on the stored numbers of the rows `1349`, `1350`, `1351`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1350 : outerTest entries1349 entries1350 entries1351 = true := by
  cega

/-- The test of the row `1351` passes on the stored numbers of the rows `1350`, `1351`, `1352`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1351 : outerTest entries1350 entries1351 entries1352 = true := by
  cega

/-- The test `rowTest j` passes for `1344 ≤ j ≤ 1351`. -/
theorem tests168_spec (j : ℕ) (ha : 1344 ≤ j) (hb : j ≤ 1351) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1343_eq
      entries1344_eq entries1345_eq test1344
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1344_eq
      entries1345_eq entries1346_eq test1345
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1345_eq
      entries1346_eq entries1347_eq test1346
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1346_eq
      entries1347_eq entries1348_eq test1347
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1347_eq
      entries1348_eq entries1349_eq test1348
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1348_eq
      entries1349_eq entries1350_eq test1349
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1349_eq
      entries1350_eq entries1351_eq test1350
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1350_eq
      entries1351_eq entries1352_eq test1351

end NavierStokes.Nonuniqueness.Exact.November.Strain
