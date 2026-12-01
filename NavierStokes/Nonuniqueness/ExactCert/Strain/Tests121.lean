/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests113

/-!
# The rows 968 to 975 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `968` to `975` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0968` to `test0975` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests121_spec` (one example): `rowTest j` passes for the rows `968` to `975`.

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

/-- The test of the row `968` passes on the stored numbers of the rows `967`, `968`, `969`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0968 : outerTest entries0967 entries0968 entries0969 = true := by
  cega

/-- The test of the row `969` passes on the stored numbers of the rows `968`, `969`, `970`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0969 : outerTest entries0968 entries0969 entries0970 = true := by
  cega

/-- The test of the row `970` passes on the stored numbers of the rows `969`, `970`, `971`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0970 : outerTest entries0969 entries0970 entries0971 = true := by
  cega

/-- The test of the row `971` passes on the stored numbers of the rows `970`, `971`, `972`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0971 : outerTest entries0970 entries0971 entries0972 = true := by
  cega

/-- The test of the row `972` passes on the stored numbers of the rows `971`, `972`, `973`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0972 : outerTest entries0971 entries0972 entries0973 = true := by
  cega

/-- The test of the row `973` passes on the stored numbers of the rows `972`, `973`, `974`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0973 : outerTest entries0972 entries0973 entries0974 = true := by
  cega

/-- The test of the row `974` passes on the stored numbers of the rows `973`, `974`, `975`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0974 : outerTest entries0973 entries0974 entries0975 = true := by
  cega

/-- The test of the row `975` passes on the stored numbers of the rows `974`, `975`, `976`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0975 : outerTest entries0974 entries0975 entries0976 = true := by
  cega

/-- The test `rowTest j` passes for `968 ≤ j ≤ 975`. -/
theorem tests121_spec (j : ℕ) (ha : 968 ≤ j) (hb : j ≤ 975) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0967_eq
      entries0968_eq entries0969_eq test0968
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0968_eq
      entries0969_eq entries0970_eq test0969
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0969_eq
      entries0970_eq entries0971_eq test0970
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0970_eq
      entries0971_eq entries0972_eq test0971
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0971_eq
      entries0972_eq entries0973_eq test0972
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0972_eq
      entries0973_eq entries0974_eq test0973
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0973_eq
      entries0974_eq entries0975_eq test0974
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0974_eq
      entries0975_eq entries0976_eq test0975

end NavierStokes.Nonuniqueness.Exact.November.Strain
