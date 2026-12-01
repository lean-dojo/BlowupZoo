/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests146

/-!
# The rows 1232 to 1239 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1232` to `1239` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1232` to `test1239` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests154_spec` (one example): `rowTest j` passes for the rows `1232` to `1239`.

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

/-- The test of the row `1232` passes on the stored numbers of the rows `1231`, `1232`, `1233`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1232 : outerTest entries1231 entries1232 entries1233 = true := by
  cega

/-- The test of the row `1233` passes on the stored numbers of the rows `1232`, `1233`, `1234`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1233 : outerTest entries1232 entries1233 entries1234 = true := by
  cega

/-- The test of the row `1234` passes on the stored numbers of the rows `1233`, `1234`, `1235`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1234 : outerTest entries1233 entries1234 entries1235 = true := by
  cega

/-- The test of the row `1235` passes on the stored numbers of the rows `1234`, `1235`, `1236`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1235 : outerTest entries1234 entries1235 entries1236 = true := by
  cega

/-- The test of the row `1236` passes on the stored numbers of the rows `1235`, `1236`, `1237`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1236 : outerTest entries1235 entries1236 entries1237 = true := by
  cega

/-- The test of the row `1237` passes on the stored numbers of the rows `1236`, `1237`, `1238`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1237 : outerTest entries1236 entries1237 entries1238 = true := by
  cega

/-- The test of the row `1238` passes on the stored numbers of the rows `1237`, `1238`, `1239`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1238 : outerTest entries1237 entries1238 entries1239 = true := by
  cega

/-- The test of the row `1239` passes on the stored numbers of the rows `1238`, `1239`, `1240`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1239 : outerTest entries1238 entries1239 entries1240 = true := by
  cega

/-- The test `rowTest j` passes for `1232 ≤ j ≤ 1239`. -/
theorem tests154_spec (j : ℕ) (ha : 1232 ≤ j) (hb : j ≤ 1239) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1231_eq
      entries1232_eq entries1233_eq test1232
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1232_eq
      entries1233_eq entries1234_eq test1233
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1233_eq
      entries1234_eq entries1235_eq test1234
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1234_eq
      entries1235_eq entries1236_eq test1235
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1235_eq
      entries1236_eq entries1237_eq test1236
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1236_eq
      entries1237_eq entries1238_eq test1237
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1237_eq
      entries1238_eq entries1239_eq test1238
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1238_eq
      entries1239_eq entries1240_eq test1239

end NavierStokes.Nonuniqueness.Exact.November.Strain
