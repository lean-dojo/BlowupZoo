/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests101

/-!
# The rows 872 to 879 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `872` to `879` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0872` to `test0879` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests109_spec` (one example): `rowTest j` passes for the rows `872` to `879`.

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

/-- The test of the row `872` passes on the stored numbers of the rows `871`, `872`, `873`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0872 : outerTest entries0871 entries0872 entries0873 = true := by
  cega

/-- The test of the row `873` passes on the stored numbers of the rows `872`, `873`, `874`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0873 : outerTest entries0872 entries0873 entries0874 = true := by
  cega

/-- The test of the row `874` passes on the stored numbers of the rows `873`, `874`, `875`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0874 : outerTest entries0873 entries0874 entries0875 = true := by
  cega

/-- The test of the row `875` passes on the stored numbers of the rows `874`, `875`, `876`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0875 : outerTest entries0874 entries0875 entries0876 = true := by
  cega

/-- The test of the row `876` passes on the stored numbers of the rows `875`, `876`, `877`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0876 : outerTest entries0875 entries0876 entries0877 = true := by
  cega

/-- The test of the row `877` passes on the stored numbers of the rows `876`, `877`, `878`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0877 : outerTest entries0876 entries0877 entries0878 = true := by
  cega

/-- The test of the row `878` passes on the stored numbers of the rows `877`, `878`, `879`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0878 : outerTest entries0877 entries0878 entries0879 = true := by
  cega

/-- The test of the row `879` passes on the stored numbers of the rows `878`, `879`, `880`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0879 : outerTest entries0878 entries0879 entries0880 = true := by
  cega

/-- The test `rowTest j` passes for `872 ≤ j ≤ 879`. -/
theorem tests109_spec (j : ℕ) (ha : 872 ≤ j) (hb : j ≤ 879) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0871_eq
      entries0872_eq entries0873_eq test0872
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0872_eq
      entries0873_eq entries0874_eq test0873
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0873_eq
      entries0874_eq entries0875_eq test0874
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0874_eq
      entries0875_eq entries0876_eq test0875
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0875_eq
      entries0876_eq entries0877_eq test0876
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0876_eq
      entries0877_eq entries0878_eq test0877
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0877_eq
      entries0878_eq entries0879_eq test0878
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0878_eq
      entries0879_eq entries0880_eq test0879

end NavierStokes.Nonuniqueness.Exact.November.Strain
