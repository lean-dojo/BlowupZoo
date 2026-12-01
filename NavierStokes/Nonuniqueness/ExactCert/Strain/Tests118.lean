/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests110

/-!
# The rows 944 to 951 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `944` to `951` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0944` to `test0951` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests118_spec` (one example): `rowTest j` passes for the rows `944` to `951`.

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

/-- The test of the row `944` passes on the stored numbers of the rows `943`, `944`, `945`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0944 : outerTest entries0943 entries0944 entries0945 = true := by
  cega

/-- The test of the row `945` passes on the stored numbers of the rows `944`, `945`, `946`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0945 : outerTest entries0944 entries0945 entries0946 = true := by
  cega

/-- The test of the row `946` passes on the stored numbers of the rows `945`, `946`, `947`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0946 : outerTest entries0945 entries0946 entries0947 = true := by
  cega

/-- The test of the row `947` passes on the stored numbers of the rows `946`, `947`, `948`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0947 : outerTest entries0946 entries0947 entries0948 = true := by
  cega

/-- The test of the row `948` passes on the stored numbers of the rows `947`, `948`, `949`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0948 : outerTest entries0947 entries0948 entries0949 = true := by
  cega

/-- The test of the row `949` passes on the stored numbers of the rows `948`, `949`, `950`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0949 : outerTest entries0948 entries0949 entries0950 = true := by
  cega

/-- The test of the row `950` passes on the stored numbers of the rows `949`, `950`, `951`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0950 : outerTest entries0949 entries0950 entries0951 = true := by
  cega

/-- The test of the row `951` passes on the stored numbers of the rows `950`, `951`, `952`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0951 : outerTest entries0950 entries0951 entries0952 = true := by
  cega

/-- The test `rowTest j` passes for `944 ≤ j ≤ 951`. -/
theorem tests118_spec (j : ℕ) (ha : 944 ≤ j) (hb : j ≤ 951) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0943_eq
      entries0944_eq entries0945_eq test0944
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0944_eq
      entries0945_eq entries0946_eq test0945
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0945_eq
      entries0946_eq entries0947_eq test0946
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0946_eq
      entries0947_eq entries0948_eq test0947
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0947_eq
      entries0948_eq entries0949_eq test0948
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0948_eq
      entries0949_eq entries0950_eq test0949
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0949_eq
      entries0950_eq entries0951_eq test0950
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0950_eq
      entries0951_eq entries0952_eq test0951

end NavierStokes.Nonuniqueness.Exact.November.Strain
