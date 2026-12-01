/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests156

/-!
# The rows 1312 to 1319 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1312` to `1319` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1312` to `test1319` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests164_spec` (one example): `rowTest j` passes for the rows `1312` to `1319`.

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

/-- The test of the row `1312` passes on the stored numbers of the rows `1311`, `1312`, `1313`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1312 : outerTest entries1311 entries1312 entries1313 = true := by
  cega

/-- The test of the row `1313` passes on the stored numbers of the rows `1312`, `1313`, `1314`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1313 : outerTest entries1312 entries1313 entries1314 = true := by
  cega

/-- The test of the row `1314` passes on the stored numbers of the rows `1313`, `1314`, `1315`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1314 : outerTest entries1313 entries1314 entries1315 = true := by
  cega

/-- The test of the row `1315` passes on the stored numbers of the rows `1314`, `1315`, `1316`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1315 : outerTest entries1314 entries1315 entries1316 = true := by
  cega

/-- The test of the row `1316` passes on the stored numbers of the rows `1315`, `1316`, `1317`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1316 : outerTest entries1315 entries1316 entries1317 = true := by
  cega

/-- The test of the row `1317` passes on the stored numbers of the rows `1316`, `1317`, `1318`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1317 : outerTest entries1316 entries1317 entries1318 = true := by
  cega

/-- The test of the row `1318` passes on the stored numbers of the rows `1317`, `1318`, `1319`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1318 : outerTest entries1317 entries1318 entries1319 = true := by
  cega

/-- The test of the row `1319` passes on the stored numbers of the rows `1318`, `1319`, `1320`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1319 : outerTest entries1318 entries1319 entries1320 = true := by
  cega

/-- The test `rowTest j` passes for `1312 ≤ j ≤ 1319`. -/
theorem tests164_spec (j : ℕ) (ha : 1312 ≤ j) (hb : j ≤ 1319) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1311_eq
      entries1312_eq entries1313_eq test1312
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1312_eq
      entries1313_eq entries1314_eq test1313
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1313_eq
      entries1314_eq entries1315_eq test1314
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1314_eq
      entries1315_eq entries1316_eq test1315
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1315_eq
      entries1316_eq entries1317_eq test1316
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1316_eq
      entries1317_eq entries1318_eq test1317
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1317_eq
      entries1318_eq entries1319_eq test1318
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1318_eq
      entries1319_eq entries1320_eq test1319

end NavierStokes.Nonuniqueness.Exact.November.Strain
