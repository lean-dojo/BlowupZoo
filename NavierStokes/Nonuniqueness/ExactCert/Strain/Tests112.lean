/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests104

/-!
# The rows 896 to 903 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `896` to `903` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0896` to `test0903` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests112_spec` (one example): `rowTest j` passes for the rows `896` to `903`.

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

/-- The test of the row `896` passes on the stored numbers of the rows `895`, `896`, `897`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0896 : outerTest entries0895 entries0896 entries0897 = true := by
  cega

/-- The test of the row `897` passes on the stored numbers of the rows `896`, `897`, `898`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0897 : outerTest entries0896 entries0897 entries0898 = true := by
  cega

/-- The test of the row `898` passes on the stored numbers of the rows `897`, `898`, `899`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0898 : outerTest entries0897 entries0898 entries0899 = true := by
  cega

/-- The test of the row `899` passes on the stored numbers of the rows `898`, `899`, `900`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0899 : outerTest entries0898 entries0899 entries0900 = true := by
  cega

/-- The test of the row `900` passes on the stored numbers of the rows `899`, `900`, `901`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0900 : outerTest entries0899 entries0900 entries0901 = true := by
  cega

/-- The test of the row `901` passes on the stored numbers of the rows `900`, `901`, `902`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0901 : outerTest entries0900 entries0901 entries0902 = true := by
  cega

/-- The test of the row `902` passes on the stored numbers of the rows `901`, `902`, `903`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0902 : outerTest entries0901 entries0902 entries0903 = true := by
  cega

/-- The test of the row `903` passes on the stored numbers of the rows `902`, `903`, `904`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0903 : outerTest entries0902 entries0903 entries0904 = true := by
  cega

/-- The test `rowTest j` passes for `896 ≤ j ≤ 903`. -/
theorem tests112_spec (j : ℕ) (ha : 896 ≤ j) (hb : j ≤ 903) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0895_eq
      entries0896_eq entries0897_eq test0896
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0896_eq
      entries0897_eq entries0898_eq test0897
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0897_eq
      entries0898_eq entries0899_eq test0898
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0898_eq
      entries0899_eq entries0900_eq test0899
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0899_eq
      entries0900_eq entries0901_eq test0900
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0900_eq
      entries0901_eq entries0902_eq test0901
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0901_eq
      entries0902_eq entries0903_eq test0902
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0902_eq
      entries0903_eq entries0904_eq test0903

end NavierStokes.Nonuniqueness.Exact.November.Strain
