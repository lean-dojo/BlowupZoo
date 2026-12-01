/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests157

/-!
# The rows 1320 to 1327 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1320` to `1327` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1320` to `test1327` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests165_spec` (one example): `rowTest j` passes for the rows `1320` to `1327`.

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

/-- The test of the row `1320` passes on the stored numbers of the rows `1319`, `1320`, `1321`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1320 : outerTest entries1319 entries1320 entries1321 = true := by
  cega

/-- The test of the row `1321` passes on the stored numbers of the rows `1320`, `1321`, `1322`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1321 : outerTest entries1320 entries1321 entries1322 = true := by
  cega

/-- The test of the row `1322` passes on the stored numbers of the rows `1321`, `1322`, `1323`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1322 : outerTest entries1321 entries1322 entries1323 = true := by
  cega

/-- The test of the row `1323` passes on the stored numbers of the rows `1322`, `1323`, `1324`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1323 : outerTest entries1322 entries1323 entries1324 = true := by
  cega

/-- The test of the row `1324` passes on the stored numbers of the rows `1323`, `1324`, `1325`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1324 : outerTest entries1323 entries1324 entries1325 = true := by
  cega

/-- The test of the row `1325` passes on the stored numbers of the rows `1324`, `1325`, `1326`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1325 : outerTest entries1324 entries1325 entries1326 = true := by
  cega

/-- The test of the row `1326` passes on the stored numbers of the rows `1325`, `1326`, `1327`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1326 : outerTest entries1325 entries1326 entries1327 = true := by
  cega

/-- The test of the row `1327` passes on the stored numbers of the rows `1326`, `1327`, `1328`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1327 : outerTest entries1326 entries1327 entries1328 = true := by
  cega

/-- The test `rowTest j` passes for `1320 ≤ j ≤ 1327`. -/
theorem tests165_spec (j : ℕ) (ha : 1320 ≤ j) (hb : j ≤ 1327) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1319_eq
      entries1320_eq entries1321_eq test1320
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1320_eq
      entries1321_eq entries1322_eq test1321
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1321_eq
      entries1322_eq entries1323_eq test1322
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1322_eq
      entries1323_eq entries1324_eq test1323
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1323_eq
      entries1324_eq entries1325_eq test1324
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1324_eq
      entries1325_eq entries1326_eq test1325
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1325_eq
      entries1326_eq entries1327_eq test1326
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1326_eq
      entries1327_eq entries1328_eq test1327

end NavierStokes.Nonuniqueness.Exact.November.Strain
