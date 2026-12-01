/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests132

/-!
# The rows 1120 to 1127 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1120` to `1127` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1120` to `test1127` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests140_spec` (one example): `rowTest j` passes for the rows `1120` to `1127`.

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

/-- The test of the row `1120` passes on the stored numbers of the rows `1119`, `1120`, `1121`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1120 : outerTest entries1119 entries1120 entries1121 = true := by
  cega

/-- The test of the row `1121` passes on the stored numbers of the rows `1120`, `1121`, `1122`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1121 : outerTest entries1120 entries1121 entries1122 = true := by
  cega

/-- The test of the row `1122` passes on the stored numbers of the rows `1121`, `1122`, `1123`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1122 : outerTest entries1121 entries1122 entries1123 = true := by
  cega

/-- The test of the row `1123` passes on the stored numbers of the rows `1122`, `1123`, `1124`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1123 : outerTest entries1122 entries1123 entries1124 = true := by
  cega

/-- The test of the row `1124` passes on the stored numbers of the rows `1123`, `1124`, `1125`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1124 : outerTest entries1123 entries1124 entries1125 = true := by
  cega

/-- The test of the row `1125` passes on the stored numbers of the rows `1124`, `1125`, `1126`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1125 : outerTest entries1124 entries1125 entries1126 = true := by
  cega

/-- The test of the row `1126` passes on the stored numbers of the rows `1125`, `1126`, `1127`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1126 : outerTest entries1125 entries1126 entries1127 = true := by
  cega

/-- The test of the row `1127` passes on the stored numbers of the rows `1126`, `1127`, `1128`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1127 : outerTest entries1126 entries1127 entries1128 = true := by
  cega

/-- The test `rowTest j` passes for `1120 ≤ j ≤ 1127`. -/
theorem tests140_spec (j : ℕ) (ha : 1120 ≤ j) (hb : j ≤ 1127) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1119_eq
      entries1120_eq entries1121_eq test1120
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1120_eq
      entries1121_eq entries1122_eq test1121
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1121_eq
      entries1122_eq entries1123_eq test1122
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1122_eq
      entries1123_eq entries1124_eq test1123
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1123_eq
      entries1124_eq entries1125_eq test1124
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1124_eq
      entries1125_eq entries1126_eq test1125
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1125_eq
      entries1126_eq entries1127_eq test1126
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1126_eq
      entries1127_eq entries1128_eq test1127

end NavierStokes.Nonuniqueness.Exact.November.Strain
