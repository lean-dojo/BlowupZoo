/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests145

/-!
# The rows 1224 to 1231 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1224` to `1231` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1224` to `test1231` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests153_spec` (one example): `rowTest j` passes for the rows `1224` to `1231`.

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

/-- The test of the row `1224` passes on the stored numbers of the rows `1223`, `1224`, `1225`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1224 : outerTest entries1223 entries1224 entries1225 = true := by
  cega

/-- The test of the row `1225` passes on the stored numbers of the rows `1224`, `1225`, `1226`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1225 : outerTest entries1224 entries1225 entries1226 = true := by
  cega

/-- The test of the row `1226` passes on the stored numbers of the rows `1225`, `1226`, `1227`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1226 : outerTest entries1225 entries1226 entries1227 = true := by
  cega

/-- The test of the row `1227` passes on the stored numbers of the rows `1226`, `1227`, `1228`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1227 : outerTest entries1226 entries1227 entries1228 = true := by
  cega

/-- The test of the row `1228` passes on the stored numbers of the rows `1227`, `1228`, `1229`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1228 : outerTest entries1227 entries1228 entries1229 = true := by
  cega

/-- The test of the row `1229` passes on the stored numbers of the rows `1228`, `1229`, `1230`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1229 : outerTest entries1228 entries1229 entries1230 = true := by
  cega

/-- The test of the row `1230` passes on the stored numbers of the rows `1229`, `1230`, `1231`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1230 : outerTest entries1229 entries1230 entries1231 = true := by
  cega

/-- The test of the row `1231` passes on the stored numbers of the rows `1230`, `1231`, `1232`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1231 : outerTest entries1230 entries1231 entries1232 = true := by
  cega

/-- The test `rowTest j` passes for `1224 ≤ j ≤ 1231`. -/
theorem tests153_spec (j : ℕ) (ha : 1224 ≤ j) (hb : j ≤ 1231) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1223_eq
      entries1224_eq entries1225_eq test1224
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1224_eq
      entries1225_eq entries1226_eq test1225
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1225_eq
      entries1226_eq entries1227_eq test1226
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1226_eq
      entries1227_eq entries1228_eq test1227
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1227_eq
      entries1228_eq entries1229_eq test1228
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1228_eq
      entries1229_eq entries1230_eq test1229
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1229_eq
      entries1230_eq entries1231_eq test1230
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1230_eq
      entries1231_eq entries1232_eq test1231

end NavierStokes.Nonuniqueness.Exact.November.Strain
