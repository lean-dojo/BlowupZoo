/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries176
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests167

/-!
# The rows 1400 to 1407 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1400` to `1407` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1400` to `test1407` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests175_spec` (one example): `rowTest j` passes for the rows `1400` to `1407`.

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

/-- The test of the row `1400` passes on the stored numbers of the rows `1399`, `1400`, `1401`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1400 : outerTest entries1399 entries1400 entries1401 = true := by
  cega

/-- The test of the row `1401` passes on the stored numbers of the rows `1400`, `1401`, `1402`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1401 : outerTest entries1400 entries1401 entries1402 = true := by
  cega

/-- The test of the row `1402` passes on the stored numbers of the rows `1401`, `1402`, `1403`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1402 : outerTest entries1401 entries1402 entries1403 = true := by
  cega

/-- The test of the row `1403` passes on the stored numbers of the rows `1402`, `1403`, `1404`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1403 : outerTest entries1402 entries1403 entries1404 = true := by
  cega

/-- The test of the row `1404` passes on the stored numbers of the rows `1403`, `1404`, `1405`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1404 : outerTest entries1403 entries1404 entries1405 = true := by
  cega

/-- The test of the row `1405` passes on the stored numbers of the rows `1404`, `1405`, `1406`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1405 : outerTest entries1404 entries1405 entries1406 = true := by
  cega

/-- The test of the row `1406` passes on the stored numbers of the rows `1405`, `1406`, `1407`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1406 : outerTest entries1405 entries1406 entries1407 = true := by
  cega

/-- The test of the row `1407` passes on the stored numbers of the rows `1406`, `1407`, `1408`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1407 : outerTest entries1406 entries1407 entries1408 = true := by
  cega

/-- The test `rowTest j` passes for `1400 ≤ j ≤ 1407`. -/
theorem tests175_spec (j : ℕ) (ha : 1400 ≤ j) (hb : j ≤ 1407) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1399_eq
      entries1400_eq entries1401_eq test1400
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1400_eq
      entries1401_eq entries1402_eq test1401
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1401_eq
      entries1402_eq entries1403_eq test1402
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1402_eq
      entries1403_eq entries1404_eq test1403
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1403_eq
      entries1404_eq entries1405_eq test1404
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1404_eq
      entries1405_eq entries1406_eq test1405
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1405_eq
      entries1406_eq entries1407_eq test1406
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1406_eq
      entries1407_eq entries1408_eq test1407

end NavierStokes.Nonuniqueness.Exact.November.Strain
