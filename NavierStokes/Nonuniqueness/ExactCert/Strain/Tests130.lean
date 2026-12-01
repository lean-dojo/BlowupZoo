/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests122

/-!
# The rows 1040 to 1047 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1040` to `1047` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1040` to `test1047` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests130_spec` (one example): `rowTest j` passes for the rows `1040` to `1047`.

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

/-- The test of the row `1040` passes on the stored numbers of the rows `1039`, `1040`, `1041`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1040 : outerTest entries1039 entries1040 entries1041 = true := by
  cega

/-- The test of the row `1041` passes on the stored numbers of the rows `1040`, `1041`, `1042`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1041 : outerTest entries1040 entries1041 entries1042 = true := by
  cega

/-- The test of the row `1042` passes on the stored numbers of the rows `1041`, `1042`, `1043`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1042 : outerTest entries1041 entries1042 entries1043 = true := by
  cega

/-- The test of the row `1043` passes on the stored numbers of the rows `1042`, `1043`, `1044`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1043 : outerTest entries1042 entries1043 entries1044 = true := by
  cega

/-- The test of the row `1044` passes on the stored numbers of the rows `1043`, `1044`, `1045`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1044 : outerTest entries1043 entries1044 entries1045 = true := by
  cega

/-- The test of the row `1045` passes on the stored numbers of the rows `1044`, `1045`, `1046`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1045 : outerTest entries1044 entries1045 entries1046 = true := by
  cega

/-- The test of the row `1046` passes on the stored numbers of the rows `1045`, `1046`, `1047`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1046 : outerTest entries1045 entries1046 entries1047 = true := by
  cega

/-- The test of the row `1047` passes on the stored numbers of the rows `1046`, `1047`, `1048`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1047 : outerTest entries1046 entries1047 entries1048 = true := by
  cega

/-- The test `rowTest j` passes for `1040 ≤ j ≤ 1047`. -/
theorem tests130_spec (j : ℕ) (ha : 1040 ≤ j) (hb : j ≤ 1047) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1039_eq
      entries1040_eq entries1041_eq test1040
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1040_eq
      entries1041_eq entries1042_eq test1041
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1041_eq
      entries1042_eq entries1043_eq test1042
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1042_eq
      entries1043_eq entries1044_eq test1043
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1043_eq
      entries1044_eq entries1045_eq test1044
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1044_eq
      entries1045_eq entries1046_eq test1045
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1045_eq
      entries1046_eq entries1047_eq test1046
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1046_eq
      entries1047_eq entries1048_eq test1047

end NavierStokes.Nonuniqueness.Exact.November.Strain
