/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests116

/-!
# The rows 992 to 999 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `992` to `999` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0992` to `test0999` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests124_spec` (one example): `rowTest j` passes for the rows `992` to `999`.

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

/-- The test of the row `992` passes on the stored numbers of the rows `991`, `992`, `993`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0992 : outerTest entries0991 entries0992 entries0993 = true := by
  cega

/-- The test of the row `993` passes on the stored numbers of the rows `992`, `993`, `994`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0993 : outerTest entries0992 entries0993 entries0994 = true := by
  cega

/-- The test of the row `994` passes on the stored numbers of the rows `993`, `994`, `995`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0994 : outerTest entries0993 entries0994 entries0995 = true := by
  cega

/-- The test of the row `995` passes on the stored numbers of the rows `994`, `995`, `996`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0995 : outerTest entries0994 entries0995 entries0996 = true := by
  cega

/-- The test of the row `996` passes on the stored numbers of the rows `995`, `996`, `997`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0996 : outerTest entries0995 entries0996 entries0997 = true := by
  cega

/-- The test of the row `997` passes on the stored numbers of the rows `996`, `997`, `998`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0997 : outerTest entries0996 entries0997 entries0998 = true := by
  cega

/-- The test of the row `998` passes on the stored numbers of the rows `997`, `998`, `999`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0998 : outerTest entries0997 entries0998 entries0999 = true := by
  cega

/-- The test of the row `999` passes on the stored numbers of the rows `998`, `999`, `1000`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0999 : outerTest entries0998 entries0999 entries1000 = true := by
  cega

/-- The test `rowTest j` passes for `992 ≤ j ≤ 999`. -/
theorem tests124_spec (j : ℕ) (ha : 992 ≤ j) (hb : j ≤ 999) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0991_eq
      entries0992_eq entries0993_eq test0992
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0992_eq
      entries0993_eq entries0994_eq test0993
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0993_eq
      entries0994_eq entries0995_eq test0994
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0994_eq
      entries0995_eq entries0996_eq test0995
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0995_eq
      entries0996_eq entries0997_eq test0996
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0996_eq
      entries0997_eq entries0998_eq test0997
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0997_eq
      entries0998_eq entries0999_eq test0998
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0998_eq
      entries0999_eq entries1000_eq test0999

end NavierStokes.Nonuniqueness.Exact.November.Strain
