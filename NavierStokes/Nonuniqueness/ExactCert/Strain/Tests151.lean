/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests143

/-!
# The rows 1208 to 1215 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1208` to `1215` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1208` to `test1215` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests151_spec` (one example): `rowTest j` passes for the rows `1208` to `1215`.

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

/-- The test of the row `1208` passes on the stored numbers of the rows `1207`, `1208`, `1209`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1208 : outerTest entries1207 entries1208 entries1209 = true := by
  cega

/-- The test of the row `1209` passes on the stored numbers of the rows `1208`, `1209`, `1210`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1209 : outerTest entries1208 entries1209 entries1210 = true := by
  cega

/-- The test of the row `1210` passes on the stored numbers of the rows `1209`, `1210`, `1211`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1210 : outerTest entries1209 entries1210 entries1211 = true := by
  cega

/-- The test of the row `1211` passes on the stored numbers of the rows `1210`, `1211`, `1212`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1211 : outerTest entries1210 entries1211 entries1212 = true := by
  cega

/-- The test of the row `1212` passes on the stored numbers of the rows `1211`, `1212`, `1213`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1212 : outerTest entries1211 entries1212 entries1213 = true := by
  cega

/-- The test of the row `1213` passes on the stored numbers of the rows `1212`, `1213`, `1214`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1213 : outerTest entries1212 entries1213 entries1214 = true := by
  cega

/-- The test of the row `1214` passes on the stored numbers of the rows `1213`, `1214`, `1215`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1214 : outerTest entries1213 entries1214 entries1215 = true := by
  cega

/-- The test of the row `1215` passes on the stored numbers of the rows `1214`, `1215`, `1216`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1215 : outerTest entries1214 entries1215 entries1216 = true := by
  cega

/-- The test `rowTest j` passes for `1208 ≤ j ≤ 1215`. -/
theorem tests151_spec (j : ℕ) (ha : 1208 ≤ j) (hb : j ≤ 1215) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1207_eq
      entries1208_eq entries1209_eq test1208
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1208_eq
      entries1209_eq entries1210_eq test1209
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1209_eq
      entries1210_eq entries1211_eq test1210
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1210_eq
      entries1211_eq entries1212_eq test1211
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1211_eq
      entries1212_eq entries1213_eq test1212
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1212_eq
      entries1213_eq entries1214_eq test1213
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1213_eq
      entries1214_eq entries1215_eq test1214
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1214_eq
      entries1215_eq entries1216_eq test1215

end NavierStokes.Nonuniqueness.Exact.November.Strain
