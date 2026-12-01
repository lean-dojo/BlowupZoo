/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests127

/-!
# The rows 1080 to 1087 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1080` to `1087` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1080` to `test1087` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests135_spec` (one example): `rowTest j` passes for the rows `1080` to `1087`.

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

/-- The test of the row `1080` passes on the stored numbers of the rows `1079`, `1080`, `1081`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1080 : outerTest entries1079 entries1080 entries1081 = true := by
  cega

/-- The test of the row `1081` passes on the stored numbers of the rows `1080`, `1081`, `1082`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1081 : outerTest entries1080 entries1081 entries1082 = true := by
  cega

/-- The test of the row `1082` passes on the stored numbers of the rows `1081`, `1082`, `1083`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1082 : outerTest entries1081 entries1082 entries1083 = true := by
  cega

/-- The test of the row `1083` passes on the stored numbers of the rows `1082`, `1083`, `1084`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1083 : outerTest entries1082 entries1083 entries1084 = true := by
  cega

/-- The test of the row `1084` passes on the stored numbers of the rows `1083`, `1084`, `1085`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1084 : outerTest entries1083 entries1084 entries1085 = true := by
  cega

/-- The test of the row `1085` passes on the stored numbers of the rows `1084`, `1085`, `1086`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1085 : outerTest entries1084 entries1085 entries1086 = true := by
  cega

/-- The test of the row `1086` passes on the stored numbers of the rows `1085`, `1086`, `1087`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1086 : outerTest entries1085 entries1086 entries1087 = true := by
  cega

/-- The test of the row `1087` passes on the stored numbers of the rows `1086`, `1087`, `1088`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1087 : outerTest entries1086 entries1087 entries1088 = true := by
  cega

/-- The test `rowTest j` passes for `1080 ≤ j ≤ 1087`. -/
theorem tests135_spec (j : ℕ) (ha : 1080 ≤ j) (hb : j ≤ 1087) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1079_eq
      entries1080_eq entries1081_eq test1080
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1080_eq
      entries1081_eq entries1082_eq test1081
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1081_eq
      entries1082_eq entries1083_eq test1082
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1082_eq
      entries1083_eq entries1084_eq test1083
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1083_eq
      entries1084_eq entries1085_eq test1084
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1084_eq
      entries1085_eq entries1086_eq test1085
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1085_eq
      entries1086_eq entries1087_eq test1086
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1086_eq
      entries1087_eq entries1088_eq test1087

end NavierStokes.Nonuniqueness.Exact.November.Strain
