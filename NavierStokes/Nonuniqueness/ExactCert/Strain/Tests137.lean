/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests129

/-!
# The rows 1096 to 1103 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1096` to `1103` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1096` to `test1103` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests137_spec` (one example): `rowTest j` passes for the rows `1096` to `1103`.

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

/-- The test of the row `1096` passes on the stored numbers of the rows `1095`, `1096`, `1097`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1096 : outerTest entries1095 entries1096 entries1097 = true := by
  cega

/-- The test of the row `1097` passes on the stored numbers of the rows `1096`, `1097`, `1098`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1097 : outerTest entries1096 entries1097 entries1098 = true := by
  cega

/-- The test of the row `1098` passes on the stored numbers of the rows `1097`, `1098`, `1099`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1098 : outerTest entries1097 entries1098 entries1099 = true := by
  cega

/-- The test of the row `1099` passes on the stored numbers of the rows `1098`, `1099`, `1100`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1099 : outerTest entries1098 entries1099 entries1100 = true := by
  cega

/-- The test of the row `1100` passes on the stored numbers of the rows `1099`, `1100`, `1101`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1100 : outerTest entries1099 entries1100 entries1101 = true := by
  cega

/-- The test of the row `1101` passes on the stored numbers of the rows `1100`, `1101`, `1102`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1101 : outerTest entries1100 entries1101 entries1102 = true := by
  cega

/-- The test of the row `1102` passes on the stored numbers of the rows `1101`, `1102`, `1103`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1102 : outerTest entries1101 entries1102 entries1103 = true := by
  cega

/-- The test of the row `1103` passes on the stored numbers of the rows `1102`, `1103`, `1104`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1103 : outerTest entries1102 entries1103 entries1104 = true := by
  cega

/-- The test `rowTest j` passes for `1096 ≤ j ≤ 1103`. -/
theorem tests137_spec (j : ℕ) (ha : 1096 ≤ j) (hb : j ≤ 1103) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1095_eq
      entries1096_eq entries1097_eq test1096
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1096_eq
      entries1097_eq entries1098_eq test1097
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1097_eq
      entries1098_eq entries1099_eq test1098
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1098_eq
      entries1099_eq entries1100_eq test1099
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1099_eq
      entries1100_eq entries1101_eq test1100
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1100_eq
      entries1101_eq entries1102_eq test1101
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1101_eq
      entries1102_eq entries1103_eq test1102
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1102_eq
      entries1103_eq entries1104_eq test1103

end NavierStokes.Nonuniqueness.Exact.November.Strain
