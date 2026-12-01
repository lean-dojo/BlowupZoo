/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests123

/-!
# The rows 1048 to 1055 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1048` to `1055` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1048` to `test1055` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests131_spec` (one example): `rowTest j` passes for the rows `1048` to `1055`.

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

/-- The test of the row `1048` passes on the stored numbers of the rows `1047`, `1048`, `1049`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1048 : outerTest entries1047 entries1048 entries1049 = true := by
  cega

/-- The test of the row `1049` passes on the stored numbers of the rows `1048`, `1049`, `1050`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1049 : outerTest entries1048 entries1049 entries1050 = true := by
  cega

/-- The test of the row `1050` passes on the stored numbers of the rows `1049`, `1050`, `1051`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1050 : outerTest entries1049 entries1050 entries1051 = true := by
  cega

/-- The test of the row `1051` passes on the stored numbers of the rows `1050`, `1051`, `1052`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1051 : outerTest entries1050 entries1051 entries1052 = true := by
  cega

/-- The test of the row `1052` passes on the stored numbers of the rows `1051`, `1052`, `1053`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1052 : outerTest entries1051 entries1052 entries1053 = true := by
  cega

/-- The test of the row `1053` passes on the stored numbers of the rows `1052`, `1053`, `1054`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1053 : outerTest entries1052 entries1053 entries1054 = true := by
  cega

/-- The test of the row `1054` passes on the stored numbers of the rows `1053`, `1054`, `1055`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1054 : outerTest entries1053 entries1054 entries1055 = true := by
  cega

/-- The test of the row `1055` passes on the stored numbers of the rows `1054`, `1055`, `1056`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1055 : outerTest entries1054 entries1055 entries1056 = true := by
  cega

/-- The test `rowTest j` passes for `1048 ≤ j ≤ 1055`. -/
theorem tests131_spec (j : ℕ) (ha : 1048 ≤ j) (hb : j ≤ 1055) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1047_eq
      entries1048_eq entries1049_eq test1048
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1048_eq
      entries1049_eq entries1050_eq test1049
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1049_eq
      entries1050_eq entries1051_eq test1050
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1050_eq
      entries1051_eq entries1052_eq test1051
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1051_eq
      entries1052_eq entries1053_eq test1052
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1052_eq
      entries1053_eq entries1054_eq test1053
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1053_eq
      entries1054_eq entries1055_eq test1054
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1054_eq
      entries1055_eq entries1056_eq test1055

end NavierStokes.Nonuniqueness.Exact.November.Strain
