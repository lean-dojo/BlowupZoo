/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests126

/-!
# The rows 1072 to 1079 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1072` to `1079` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1072` to `test1079` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests134_spec` (one example): `rowTest j` passes for the rows `1072` to `1079`.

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

/-- The test of the row `1072` passes on the stored numbers of the rows `1071`, `1072`, `1073`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1072 : outerTest entries1071 entries1072 entries1073 = true := by
  cega

/-- The test of the row `1073` passes on the stored numbers of the rows `1072`, `1073`, `1074`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1073 : outerTest entries1072 entries1073 entries1074 = true := by
  cega

/-- The test of the row `1074` passes on the stored numbers of the rows `1073`, `1074`, `1075`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1074 : outerTest entries1073 entries1074 entries1075 = true := by
  cega

/-- The test of the row `1075` passes on the stored numbers of the rows `1074`, `1075`, `1076`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1075 : outerTest entries1074 entries1075 entries1076 = true := by
  cega

/-- The test of the row `1076` passes on the stored numbers of the rows `1075`, `1076`, `1077`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1076 : outerTest entries1075 entries1076 entries1077 = true := by
  cega

/-- The test of the row `1077` passes on the stored numbers of the rows `1076`, `1077`, `1078`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1077 : outerTest entries1076 entries1077 entries1078 = true := by
  cega

/-- The test of the row `1078` passes on the stored numbers of the rows `1077`, `1078`, `1079`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1078 : outerTest entries1077 entries1078 entries1079 = true := by
  cega

/-- The test of the row `1079` passes on the stored numbers of the rows `1078`, `1079`, `1080`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1079 : outerTest entries1078 entries1079 entries1080 = true := by
  cega

/-- The test `rowTest j` passes for `1072 ≤ j ≤ 1079`. -/
theorem tests134_spec (j : ℕ) (ha : 1072 ≤ j) (hb : j ≤ 1079) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1071_eq
      entries1072_eq entries1073_eq test1072
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1072_eq
      entries1073_eq entries1074_eq test1073
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1073_eq
      entries1074_eq entries1075_eq test1074
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1074_eq
      entries1075_eq entries1076_eq test1075
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1075_eq
      entries1076_eq entries1077_eq test1076
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1076_eq
      entries1077_eq entries1078_eq test1077
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1077_eq
      entries1078_eq entries1079_eq test1078
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1078_eq
      entries1079_eq entries1080_eq test1079

end NavierStokes.Nonuniqueness.Exact.November.Strain
