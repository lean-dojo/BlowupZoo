/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests151

/-!
# The rows 1272 to 1279 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1272` to `1279` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1272` to `test1279` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests159_spec` (one example): `rowTest j` passes for the rows `1272` to `1279`.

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

/-- The test of the row `1272` passes on the stored numbers of the rows `1271`, `1272`, `1273`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1272 : outerTest entries1271 entries1272 entries1273 = true := by
  cega

/-- The test of the row `1273` passes on the stored numbers of the rows `1272`, `1273`, `1274`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1273 : outerTest entries1272 entries1273 entries1274 = true := by
  cega

/-- The test of the row `1274` passes on the stored numbers of the rows `1273`, `1274`, `1275`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1274 : outerTest entries1273 entries1274 entries1275 = true := by
  cega

/-- The test of the row `1275` passes on the stored numbers of the rows `1274`, `1275`, `1276`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1275 : outerTest entries1274 entries1275 entries1276 = true := by
  cega

/-- The test of the row `1276` passes on the stored numbers of the rows `1275`, `1276`, `1277`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1276 : outerTest entries1275 entries1276 entries1277 = true := by
  cega

/-- The test of the row `1277` passes on the stored numbers of the rows `1276`, `1277`, `1278`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1277 : outerTest entries1276 entries1277 entries1278 = true := by
  cega

/-- The test of the row `1278` passes on the stored numbers of the rows `1277`, `1278`, `1279`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1278 : outerTest entries1277 entries1278 entries1279 = true := by
  cega

/-- The test of the row `1279` passes on the stored numbers of the rows `1278`, `1279`, `1280`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1279 : outerTest entries1278 entries1279 entries1280 = true := by
  cega

/-- The test `rowTest j` passes for `1272 ≤ j ≤ 1279`. -/
theorem tests159_spec (j : ℕ) (ha : 1272 ≤ j) (hb : j ≤ 1279) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1271_eq
      entries1272_eq entries1273_eq test1272
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1272_eq
      entries1273_eq entries1274_eq test1273
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1273_eq
      entries1274_eq entries1275_eq test1274
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1274_eq
      entries1275_eq entries1276_eq test1275
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1275_eq
      entries1276_eq entries1277_eq test1276
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1276_eq
      entries1277_eq entries1278_eq test1277
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1277_eq
      entries1278_eq entries1279_eq test1278
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1278_eq
      entries1279_eq entries1280_eq test1279

end NavierStokes.Nonuniqueness.Exact.November.Strain
