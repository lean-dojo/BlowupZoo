/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests155

/-!
# The rows 1304 to 1311 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1304` to `1311` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1304` to `test1311` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests163_spec` (one example): `rowTest j` passes for the rows `1304` to `1311`.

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

/-- The test of the row `1304` passes on the stored numbers of the rows `1303`, `1304`, `1305`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1304 : outerTest entries1303 entries1304 entries1305 = true := by
  cega

/-- The test of the row `1305` passes on the stored numbers of the rows `1304`, `1305`, `1306`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1305 : outerTest entries1304 entries1305 entries1306 = true := by
  cega

/-- The test of the row `1306` passes on the stored numbers of the rows `1305`, `1306`, `1307`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1306 : outerTest entries1305 entries1306 entries1307 = true := by
  cega

/-- The test of the row `1307` passes on the stored numbers of the rows `1306`, `1307`, `1308`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1307 : outerTest entries1306 entries1307 entries1308 = true := by
  cega

/-- The test of the row `1308` passes on the stored numbers of the rows `1307`, `1308`, `1309`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1308 : outerTest entries1307 entries1308 entries1309 = true := by
  cega

/-- The test of the row `1309` passes on the stored numbers of the rows `1308`, `1309`, `1310`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1309 : outerTest entries1308 entries1309 entries1310 = true := by
  cega

/-- The test of the row `1310` passes on the stored numbers of the rows `1309`, `1310`, `1311`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1310 : outerTest entries1309 entries1310 entries1311 = true := by
  cega

/-- The test of the row `1311` passes on the stored numbers of the rows `1310`, `1311`, `1312`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1311 : outerTest entries1310 entries1311 entries1312 = true := by
  cega

/-- The test `rowTest j` passes for `1304 ≤ j ≤ 1311`. -/
theorem tests163_spec (j : ℕ) (ha : 1304 ≤ j) (hb : j ≤ 1311) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1303_eq
      entries1304_eq entries1305_eq test1304
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1304_eq
      entries1305_eq entries1306_eq test1305
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1305_eq
      entries1306_eq entries1307_eq test1306
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1306_eq
      entries1307_eq entries1308_eq test1307
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1307_eq
      entries1308_eq entries1309_eq test1308
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1308_eq
      entries1309_eq entries1310_eq test1309
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1309_eq
      entries1310_eq entries1311_eq test1310
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1310_eq
      entries1311_eq entries1312_eq test1311

end NavierStokes.Nonuniqueness.Exact.November.Strain
