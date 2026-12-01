/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests114

/-!
# The rows 976 to 983 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `976` to `983` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0976` to `test0983` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests122_spec` (one example): `rowTest j` passes for the rows `976` to `983`.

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

/-- The test of the row `976` passes on the stored numbers of the rows `975`, `976`, `977`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0976 : outerTest entries0975 entries0976 entries0977 = true := by
  cega

/-- The test of the row `977` passes on the stored numbers of the rows `976`, `977`, `978`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0977 : outerTest entries0976 entries0977 entries0978 = true := by
  cega

/-- The test of the row `978` passes on the stored numbers of the rows `977`, `978`, `979`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0978 : outerTest entries0977 entries0978 entries0979 = true := by
  cega

/-- The test of the row `979` passes on the stored numbers of the rows `978`, `979`, `980`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0979 : outerTest entries0978 entries0979 entries0980 = true := by
  cega

/-- The test of the row `980` passes on the stored numbers of the rows `979`, `980`, `981`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0980 : outerTest entries0979 entries0980 entries0981 = true := by
  cega

/-- The test of the row `981` passes on the stored numbers of the rows `980`, `981`, `982`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0981 : outerTest entries0980 entries0981 entries0982 = true := by
  cega

/-- The test of the row `982` passes on the stored numbers of the rows `981`, `982`, `983`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0982 : outerTest entries0981 entries0982 entries0983 = true := by
  cega

/-- The test of the row `983` passes on the stored numbers of the rows `982`, `983`, `984`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0983 : outerTest entries0982 entries0983 entries0984 = true := by
  cega

/-- The test `rowTest j` passes for `976 ≤ j ≤ 983`. -/
theorem tests122_spec (j : ℕ) (ha : 976 ≤ j) (hb : j ≤ 983) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0975_eq
      entries0976_eq entries0977_eq test0976
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0976_eq
      entries0977_eq entries0978_eq test0977
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0977_eq
      entries0978_eq entries0979_eq test0978
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0978_eq
      entries0979_eq entries0980_eq test0979
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0979_eq
      entries0980_eq entries0981_eq test0980
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0980_eq
      entries0981_eq entries0982_eq test0981
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0981_eq
      entries0982_eq entries0983_eq test0982
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0982_eq
      entries0983_eq entries0984_eq test0983

end NavierStokes.Nonuniqueness.Exact.November.Strain
