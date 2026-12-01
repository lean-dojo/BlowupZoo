/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests117

/-!
# The rows 1000 to 1007 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1000` to `1007` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1000` to `test1007` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests125_spec` (one example): `rowTest j` passes for the rows `1000` to `1007`.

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

/-- The test of the row `1000` passes on the stored numbers of the rows `999`, `1000`, `1001`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1000 : outerTest entries0999 entries1000 entries1001 = true := by
  cega

/-- The test of the row `1001` passes on the stored numbers of the rows `1000`, `1001`, `1002`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1001 : outerTest entries1000 entries1001 entries1002 = true := by
  cega

/-- The test of the row `1002` passes on the stored numbers of the rows `1001`, `1002`, `1003`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1002 : outerTest entries1001 entries1002 entries1003 = true := by
  cega

/-- The test of the row `1003` passes on the stored numbers of the rows `1002`, `1003`, `1004`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1003 : outerTest entries1002 entries1003 entries1004 = true := by
  cega

/-- The test of the row `1004` passes on the stored numbers of the rows `1003`, `1004`, `1005`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1004 : outerTest entries1003 entries1004 entries1005 = true := by
  cega

/-- The test of the row `1005` passes on the stored numbers of the rows `1004`, `1005`, `1006`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1005 : outerTest entries1004 entries1005 entries1006 = true := by
  cega

/-- The test of the row `1006` passes on the stored numbers of the rows `1005`, `1006`, `1007`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1006 : outerTest entries1005 entries1006 entries1007 = true := by
  cega

/-- The test of the row `1007` passes on the stored numbers of the rows `1006`, `1007`, `1008`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1007 : outerTest entries1006 entries1007 entries1008 = true := by
  cega

/-- The test `rowTest j` passes for `1000 ≤ j ≤ 1007`. -/
theorem tests125_spec (j : ℕ) (ha : 1000 ≤ j) (hb : j ≤ 1007) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0999_eq
      entries1000_eq entries1001_eq test1000
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1000_eq
      entries1001_eq entries1002_eq test1001
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1001_eq
      entries1002_eq entries1003_eq test1002
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1002_eq
      entries1003_eq entries1004_eq test1003
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1003_eq
      entries1004_eq entries1005_eq test1004
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1004_eq
      entries1005_eq entries1006_eq test1005
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1005_eq
      entries1006_eq entries1007_eq test1006
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1006_eq
      entries1007_eq entries1008_eq test1007

end NavierStokes.Nonuniqueness.Exact.November.Strain
