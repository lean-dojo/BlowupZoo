/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests165

/-!
# The rows 1384 to 1391 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1384` to `1391` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1384` to `test1391` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests173_spec` (one example): `rowTest j` passes for the rows `1384` to `1391`.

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

/-- The test of the row `1384` passes on the stored numbers of the rows `1383`, `1384`, `1385`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1384 : outerTest entries1383 entries1384 entries1385 = true := by
  cega

/-- The test of the row `1385` passes on the stored numbers of the rows `1384`, `1385`, `1386`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1385 : outerTest entries1384 entries1385 entries1386 = true := by
  cega

/-- The test of the row `1386` passes on the stored numbers of the rows `1385`, `1386`, `1387`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1386 : outerTest entries1385 entries1386 entries1387 = true := by
  cega

/-- The test of the row `1387` passes on the stored numbers of the rows `1386`, `1387`, `1388`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1387 : outerTest entries1386 entries1387 entries1388 = true := by
  cega

/-- The test of the row `1388` passes on the stored numbers of the rows `1387`, `1388`, `1389`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1388 : outerTest entries1387 entries1388 entries1389 = true := by
  cega

/-- The test of the row `1389` passes on the stored numbers of the rows `1388`, `1389`, `1390`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1389 : outerTest entries1388 entries1389 entries1390 = true := by
  cega

/-- The test of the row `1390` passes on the stored numbers of the rows `1389`, `1390`, `1391`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1390 : outerTest entries1389 entries1390 entries1391 = true := by
  cega

/-- The test of the row `1391` passes on the stored numbers of the rows `1390`, `1391`, `1392`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1391 : outerTest entries1390 entries1391 entries1392 = true := by
  cega

/-- The test `rowTest j` passes for `1384 ≤ j ≤ 1391`. -/
theorem tests173_spec (j : ℕ) (ha : 1384 ≤ j) (hb : j ≤ 1391) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1383_eq
      entries1384_eq entries1385_eq test1384
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1384_eq
      entries1385_eq entries1386_eq test1385
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1385_eq
      entries1386_eq entries1387_eq test1386
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1386_eq
      entries1387_eq entries1388_eq test1387
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1387_eq
      entries1388_eq entries1389_eq test1388
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1388_eq
      entries1389_eq entries1390_eq test1389
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1389_eq
      entries1390_eq entries1391_eq test1390
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1390_eq
      entries1391_eq entries1392_eq test1391

end NavierStokes.Nonuniqueness.Exact.November.Strain
