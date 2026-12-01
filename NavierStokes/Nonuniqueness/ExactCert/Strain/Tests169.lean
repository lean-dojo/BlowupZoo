/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests161

/-!
# The rows 1352 to 1359 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1352` to `1359` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1352` to `test1359` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests169_spec` (one example): `rowTest j` passes for the rows `1352` to `1359`.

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

/-- The test of the row `1352` passes on the stored numbers of the rows `1351`, `1352`, `1353`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1352 : outerTest entries1351 entries1352 entries1353 = true := by
  cega

/-- The test of the row `1353` passes on the stored numbers of the rows `1352`, `1353`, `1354`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1353 : outerTest entries1352 entries1353 entries1354 = true := by
  cega

/-- The test of the row `1354` passes on the stored numbers of the rows `1353`, `1354`, `1355`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1354 : outerTest entries1353 entries1354 entries1355 = true := by
  cega

/-- The test of the row `1355` passes on the stored numbers of the rows `1354`, `1355`, `1356`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1355 : outerTest entries1354 entries1355 entries1356 = true := by
  cega

/-- The test of the row `1356` passes on the stored numbers of the rows `1355`, `1356`, `1357`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1356 : outerTest entries1355 entries1356 entries1357 = true := by
  cega

/-- The test of the row `1357` passes on the stored numbers of the rows `1356`, `1357`, `1358`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1357 : outerTest entries1356 entries1357 entries1358 = true := by
  cega

/-- The test of the row `1358` passes on the stored numbers of the rows `1357`, `1358`, `1359`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1358 : outerTest entries1357 entries1358 entries1359 = true := by
  cega

/-- The test of the row `1359` passes on the stored numbers of the rows `1358`, `1359`, `1360`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1359 : outerTest entries1358 entries1359 entries1360 = true := by
  cega

/-- The test `rowTest j` passes for `1352 ≤ j ≤ 1359`. -/
theorem tests169_spec (j : ℕ) (ha : 1352 ≤ j) (hb : j ≤ 1359) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1351_eq
      entries1352_eq entries1353_eq test1352
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1352_eq
      entries1353_eq entries1354_eq test1353
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1353_eq
      entries1354_eq entries1355_eq test1354
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1354_eq
      entries1355_eq entries1356_eq test1355
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1355_eq
      entries1356_eq entries1357_eq test1356
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1356_eq
      entries1357_eq entries1358_eq test1357
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1357_eq
      entries1358_eq entries1359_eq test1358
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1358_eq
      entries1359_eq entries1360_eq test1359

end NavierStokes.Nonuniqueness.Exact.November.Strain
