/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests147

/-!
# The rows 1240 to 1247 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1240` to `1247` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1240` to `test1247` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests155_spec` (one example): `rowTest j` passes for the rows `1240` to `1247`.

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

/-- The test of the row `1240` passes on the stored numbers of the rows `1239`, `1240`, `1241`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1240 : outerTest entries1239 entries1240 entries1241 = true := by
  cega

/-- The test of the row `1241` passes on the stored numbers of the rows `1240`, `1241`, `1242`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1241 : outerTest entries1240 entries1241 entries1242 = true := by
  cega

/-- The test of the row `1242` passes on the stored numbers of the rows `1241`, `1242`, `1243`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1242 : outerTest entries1241 entries1242 entries1243 = true := by
  cega

/-- The test of the row `1243` passes on the stored numbers of the rows `1242`, `1243`, `1244`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1243 : outerTest entries1242 entries1243 entries1244 = true := by
  cega

/-- The test of the row `1244` passes on the stored numbers of the rows `1243`, `1244`, `1245`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1244 : outerTest entries1243 entries1244 entries1245 = true := by
  cega

/-- The test of the row `1245` passes on the stored numbers of the rows `1244`, `1245`, `1246`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1245 : outerTest entries1244 entries1245 entries1246 = true := by
  cega

/-- The test of the row `1246` passes on the stored numbers of the rows `1245`, `1246`, `1247`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1246 : outerTest entries1245 entries1246 entries1247 = true := by
  cega

/-- The test of the row `1247` passes on the stored numbers of the rows `1246`, `1247`, `1248`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1247 : outerTest entries1246 entries1247 entries1248 = true := by
  cega

/-- The test `rowTest j` passes for `1240 ≤ j ≤ 1247`. -/
theorem tests155_spec (j : ℕ) (ha : 1240 ≤ j) (hb : j ≤ 1247) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1239_eq
      entries1240_eq entries1241_eq test1240
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1240_eq
      entries1241_eq entries1242_eq test1241
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1241_eq
      entries1242_eq entries1243_eq test1242
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1242_eq
      entries1243_eq entries1244_eq test1243
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1243_eq
      entries1244_eq entries1245_eq test1244
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1244_eq
      entries1245_eq entries1246_eq test1245
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1245_eq
      entries1246_eq entries1247_eq test1246
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1246_eq
      entries1247_eq entries1248_eq test1247

end NavierStokes.Nonuniqueness.Exact.November.Strain
