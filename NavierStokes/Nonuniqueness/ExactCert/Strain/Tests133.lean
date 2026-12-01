/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests125

/-!
# The rows 1064 to 1071 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1064` to `1071` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1064` to `test1071` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests133_spec` (one example): `rowTest j` passes for the rows `1064` to `1071`.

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

/-- The test of the row `1064` passes on the stored numbers of the rows `1063`, `1064`, `1065`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1064 : outerTest entries1063 entries1064 entries1065 = true := by
  cega

/-- The test of the row `1065` passes on the stored numbers of the rows `1064`, `1065`, `1066`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1065 : outerTest entries1064 entries1065 entries1066 = true := by
  cega

/-- The test of the row `1066` passes on the stored numbers of the rows `1065`, `1066`, `1067`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1066 : outerTest entries1065 entries1066 entries1067 = true := by
  cega

/-- The test of the row `1067` passes on the stored numbers of the rows `1066`, `1067`, `1068`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1067 : outerTest entries1066 entries1067 entries1068 = true := by
  cega

/-- The test of the row `1068` passes on the stored numbers of the rows `1067`, `1068`, `1069`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1068 : outerTest entries1067 entries1068 entries1069 = true := by
  cega

/-- The test of the row `1069` passes on the stored numbers of the rows `1068`, `1069`, `1070`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1069 : outerTest entries1068 entries1069 entries1070 = true := by
  cega

/-- The test of the row `1070` passes on the stored numbers of the rows `1069`, `1070`, `1071`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1070 : outerTest entries1069 entries1070 entries1071 = true := by
  cega

/-- The test of the row `1071` passes on the stored numbers of the rows `1070`, `1071`, `1072`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1071 : outerTest entries1070 entries1071 entries1072 = true := by
  cega

/-- The test `rowTest j` passes for `1064 ≤ j ≤ 1071`. -/
theorem tests133_spec (j : ℕ) (ha : 1064 ≤ j) (hb : j ≤ 1071) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1063_eq
      entries1064_eq entries1065_eq test1064
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1064_eq
      entries1065_eq entries1066_eq test1065
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1065_eq
      entries1066_eq entries1067_eq test1066
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1066_eq
      entries1067_eq entries1068_eq test1067
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1067_eq
      entries1068_eq entries1069_eq test1068
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1068_eq
      entries1069_eq entries1070_eq test1069
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1069_eq
      entries1070_eq entries1071_eq test1070
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1070_eq
      entries1071_eq entries1072_eq test1071

end NavierStokes.Nonuniqueness.Exact.November.Strain
