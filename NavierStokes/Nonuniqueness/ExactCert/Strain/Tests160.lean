/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests152

/-!
# The rows 1280 to 1287 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1280` to `1287` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1280` to `test1287` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests160_spec` (one example): `rowTest j` passes for the rows `1280` to `1287`.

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

/-- The test of the row `1280` passes on the stored numbers of the rows `1279`, `1280`, `1281`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1280 : outerTest entries1279 entries1280 entries1281 = true := by
  cega

/-- The test of the row `1281` passes on the stored numbers of the rows `1280`, `1281`, `1282`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1281 : outerTest entries1280 entries1281 entries1282 = true := by
  cega

/-- The test of the row `1282` passes on the stored numbers of the rows `1281`, `1282`, `1283`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1282 : outerTest entries1281 entries1282 entries1283 = true := by
  cega

/-- The test of the row `1283` passes on the stored numbers of the rows `1282`, `1283`, `1284`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1283 : outerTest entries1282 entries1283 entries1284 = true := by
  cega

/-- The test of the row `1284` passes on the stored numbers of the rows `1283`, `1284`, `1285`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1284 : outerTest entries1283 entries1284 entries1285 = true := by
  cega

/-- The test of the row `1285` passes on the stored numbers of the rows `1284`, `1285`, `1286`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1285 : outerTest entries1284 entries1285 entries1286 = true := by
  cega

/-- The test of the row `1286` passes on the stored numbers of the rows `1285`, `1286`, `1287`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1286 : outerTest entries1285 entries1286 entries1287 = true := by
  cega

/-- The test of the row `1287` passes on the stored numbers of the rows `1286`, `1287`, `1288`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1287 : outerTest entries1286 entries1287 entries1288 = true := by
  cega

/-- The test `rowTest j` passes for `1280 ≤ j ≤ 1287`. -/
theorem tests160_spec (j : ℕ) (ha : 1280 ≤ j) (hb : j ≤ 1287) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1279_eq
      entries1280_eq entries1281_eq test1280
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1280_eq
      entries1281_eq entries1282_eq test1281
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1281_eq
      entries1282_eq entries1283_eq test1282
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1282_eq
      entries1283_eq entries1284_eq test1283
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1283_eq
      entries1284_eq entries1285_eq test1284
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1284_eq
      entries1285_eq entries1286_eq test1285
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1285_eq
      entries1286_eq entries1287_eq test1286
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1286_eq
      entries1287_eq entries1288_eq test1287

end NavierStokes.Nonuniqueness.Exact.November.Strain
