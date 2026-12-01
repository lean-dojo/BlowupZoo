/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests105

/-!
# The rows 904 to 911 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `904` to `911` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0904` to `test0911` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests113_spec` (one example): `rowTest j` passes for the rows `904` to `911`.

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

/-- The test of the row `904` passes on the stored numbers of the rows `903`, `904`, `905`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0904 : outerTest entries0903 entries0904 entries0905 = true := by
  cega

/-- The test of the row `905` passes on the stored numbers of the rows `904`, `905`, `906`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0905 : outerTest entries0904 entries0905 entries0906 = true := by
  cega

/-- The test of the row `906` passes on the stored numbers of the rows `905`, `906`, `907`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0906 : outerTest entries0905 entries0906 entries0907 = true := by
  cega

/-- The test of the row `907` passes on the stored numbers of the rows `906`, `907`, `908`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0907 : outerTest entries0906 entries0907 entries0908 = true := by
  cega

/-- The test of the row `908` passes on the stored numbers of the rows `907`, `908`, `909`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0908 : outerTest entries0907 entries0908 entries0909 = true := by
  cega

/-- The test of the row `909` passes on the stored numbers of the rows `908`, `909`, `910`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0909 : outerTest entries0908 entries0909 entries0910 = true := by
  cega

/-- The test of the row `910` passes on the stored numbers of the rows `909`, `910`, `911`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0910 : outerTest entries0909 entries0910 entries0911 = true := by
  cega

/-- The test of the row `911` passes on the stored numbers of the rows `910`, `911`, `912`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0911 : outerTest entries0910 entries0911 entries0912 = true := by
  cega

/-- The test `rowTest j` passes for `904 ≤ j ≤ 911`. -/
theorem tests113_spec (j : ℕ) (ha : 904 ≤ j) (hb : j ≤ 911) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0903_eq
      entries0904_eq entries0905_eq test0904
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0904_eq
      entries0905_eq entries0906_eq test0905
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0905_eq
      entries0906_eq entries0907_eq test0906
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0906_eq
      entries0907_eq entries0908_eq test0907
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0907_eq
      entries0908_eq entries0909_eq test0908
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0908_eq
      entries0909_eq entries0910_eq test0909
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0909_eq
      entries0910_eq entries0911_eq test0910
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0910_eq
      entries0911_eq entries0912_eq test0911

end NavierStokes.Nonuniqueness.Exact.November.Strain
