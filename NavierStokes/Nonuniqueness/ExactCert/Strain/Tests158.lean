/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests150

/-!
# The rows 1264 to 1271 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1264` to `1271` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1264` to `test1271` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests158_spec` (one example): `rowTest j` passes for the rows `1264` to `1271`.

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

/-- The test of the row `1264` passes on the stored numbers of the rows `1263`, `1264`, `1265`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1264 : outerTest entries1263 entries1264 entries1265 = true := by
  cega

/-- The test of the row `1265` passes on the stored numbers of the rows `1264`, `1265`, `1266`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1265 : outerTest entries1264 entries1265 entries1266 = true := by
  cega

/-- The test of the row `1266` passes on the stored numbers of the rows `1265`, `1266`, `1267`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1266 : outerTest entries1265 entries1266 entries1267 = true := by
  cega

/-- The test of the row `1267` passes on the stored numbers of the rows `1266`, `1267`, `1268`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1267 : outerTest entries1266 entries1267 entries1268 = true := by
  cega

/-- The test of the row `1268` passes on the stored numbers of the rows `1267`, `1268`, `1269`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1268 : outerTest entries1267 entries1268 entries1269 = true := by
  cega

/-- The test of the row `1269` passes on the stored numbers of the rows `1268`, `1269`, `1270`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1269 : outerTest entries1268 entries1269 entries1270 = true := by
  cega

/-- The test of the row `1270` passes on the stored numbers of the rows `1269`, `1270`, `1271`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1270 : outerTest entries1269 entries1270 entries1271 = true := by
  cega

/-- The test of the row `1271` passes on the stored numbers of the rows `1270`, `1271`, `1272`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1271 : outerTest entries1270 entries1271 entries1272 = true := by
  cega

/-- The test `rowTest j` passes for `1264 ≤ j ≤ 1271`. -/
theorem tests158_spec (j : ℕ) (ha : 1264 ≤ j) (hb : j ≤ 1271) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1263_eq
      entries1264_eq entries1265_eq test1264
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1264_eq
      entries1265_eq entries1266_eq test1265
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1265_eq
      entries1266_eq entries1267_eq test1266
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1266_eq
      entries1267_eq entries1268_eq test1267
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1267_eq
      entries1268_eq entries1269_eq test1268
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1268_eq
      entries1269_eq entries1270_eq test1269
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1269_eq
      entries1270_eq entries1271_eq test1270
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1270_eq
      entries1271_eq entries1272_eq test1271

end NavierStokes.Nonuniqueness.Exact.November.Strain
