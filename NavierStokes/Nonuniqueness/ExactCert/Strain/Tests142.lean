/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests134

/-!
# The rows 1136 to 1143 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1136` to `1143` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1136` to `test1143` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests142_spec` (one example): `rowTest j` passes for the rows `1136` to `1143`.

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

/-- The test of the row `1136` passes on the stored numbers of the rows `1135`, `1136`, `1137`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1136 : outerTest entries1135 entries1136 entries1137 = true := by
  cega

/-- The test of the row `1137` passes on the stored numbers of the rows `1136`, `1137`, `1138`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1137 : outerTest entries1136 entries1137 entries1138 = true := by
  cega

/-- The test of the row `1138` passes on the stored numbers of the rows `1137`, `1138`, `1139`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1138 : outerTest entries1137 entries1138 entries1139 = true := by
  cega

/-- The test of the row `1139` passes on the stored numbers of the rows `1138`, `1139`, `1140`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1139 : outerTest entries1138 entries1139 entries1140 = true := by
  cega

/-- The test of the row `1140` passes on the stored numbers of the rows `1139`, `1140`, `1141`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1140 : outerTest entries1139 entries1140 entries1141 = true := by
  cega

/-- The test of the row `1141` passes on the stored numbers of the rows `1140`, `1141`, `1142`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1141 : outerTest entries1140 entries1141 entries1142 = true := by
  cega

/-- The test of the row `1142` passes on the stored numbers of the rows `1141`, `1142`, `1143`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1142 : outerTest entries1141 entries1142 entries1143 = true := by
  cega

/-- The test of the row `1143` passes on the stored numbers of the rows `1142`, `1143`, `1144`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1143 : outerTest entries1142 entries1143 entries1144 = true := by
  cega

/-- The test `rowTest j` passes for `1136 ≤ j ≤ 1143`. -/
theorem tests142_spec (j : ℕ) (ha : 1136 ≤ j) (hb : j ≤ 1143) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1135_eq
      entries1136_eq entries1137_eq test1136
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1136_eq
      entries1137_eq entries1138_eq test1137
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1137_eq
      entries1138_eq entries1139_eq test1138
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1138_eq
      entries1139_eq entries1140_eq test1139
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1139_eq
      entries1140_eq entries1141_eq test1140
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1140_eq
      entries1141_eq entries1142_eq test1141
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1141_eq
      entries1142_eq entries1143_eq test1142
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1142_eq
      entries1143_eq entries1144_eq test1143

end NavierStokes.Nonuniqueness.Exact.November.Strain
