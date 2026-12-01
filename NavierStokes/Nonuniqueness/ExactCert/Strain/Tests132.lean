/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests124

/-!
# The rows 1056 to 1063 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1056` to `1063` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1056` to `test1063` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests132_spec` (one example): `rowTest j` passes for the rows `1056` to `1063`.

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

/-- The test of the row `1056` passes on the stored numbers of the rows `1055`, `1056`, `1057`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1056 : outerTest entries1055 entries1056 entries1057 = true := by
  cega

/-- The test of the row `1057` passes on the stored numbers of the rows `1056`, `1057`, `1058`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1057 : outerTest entries1056 entries1057 entries1058 = true := by
  cega

/-- The test of the row `1058` passes on the stored numbers of the rows `1057`, `1058`, `1059`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1058 : outerTest entries1057 entries1058 entries1059 = true := by
  cega

/-- The test of the row `1059` passes on the stored numbers of the rows `1058`, `1059`, `1060`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1059 : outerTest entries1058 entries1059 entries1060 = true := by
  cega

/-- The test of the row `1060` passes on the stored numbers of the rows `1059`, `1060`, `1061`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1060 : outerTest entries1059 entries1060 entries1061 = true := by
  cega

/-- The test of the row `1061` passes on the stored numbers of the rows `1060`, `1061`, `1062`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1061 : outerTest entries1060 entries1061 entries1062 = true := by
  cega

/-- The test of the row `1062` passes on the stored numbers of the rows `1061`, `1062`, `1063`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1062 : outerTest entries1061 entries1062 entries1063 = true := by
  cega

/-- The test of the row `1063` passes on the stored numbers of the rows `1062`, `1063`, `1064`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1063 : outerTest entries1062 entries1063 entries1064 = true := by
  cega

/-- The test `rowTest j` passes for `1056 ≤ j ≤ 1063`. -/
theorem tests132_spec (j : ℕ) (ha : 1056 ≤ j) (hb : j ≤ 1063) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1055_eq
      entries1056_eq entries1057_eq test1056
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1056_eq
      entries1057_eq entries1058_eq test1057
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1057_eq
      entries1058_eq entries1059_eq test1058
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1058_eq
      entries1059_eq entries1060_eq test1059
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1059_eq
      entries1060_eq entries1061_eq test1060
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1060_eq
      entries1061_eq entries1062_eq test1061
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1061_eq
      entries1062_eq entries1063_eq test1062
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1062_eq
      entries1063_eq entries1064_eq test1063

end NavierStokes.Nonuniqueness.Exact.November.Strain
