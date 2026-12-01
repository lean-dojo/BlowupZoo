/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests148

/-!
# The rows 1248 to 1255 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1248` to `1255` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1248` to `test1255` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests156_spec` (one example): `rowTest j` passes for the rows `1248` to `1255`.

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

/-- The test of the row `1248` passes on the stored numbers of the rows `1247`, `1248`, `1249`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1248 : outerTest entries1247 entries1248 entries1249 = true := by
  cega

/-- The test of the row `1249` passes on the stored numbers of the rows `1248`, `1249`, `1250`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1249 : outerTest entries1248 entries1249 entries1250 = true := by
  cega

/-- The test of the row `1250` passes on the stored numbers of the rows `1249`, `1250`, `1251`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1250 : outerTest entries1249 entries1250 entries1251 = true := by
  cega

/-- The test of the row `1251` passes on the stored numbers of the rows `1250`, `1251`, `1252`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1251 : outerTest entries1250 entries1251 entries1252 = true := by
  cega

/-- The test of the row `1252` passes on the stored numbers of the rows `1251`, `1252`, `1253`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1252 : outerTest entries1251 entries1252 entries1253 = true := by
  cega

/-- The test of the row `1253` passes on the stored numbers of the rows `1252`, `1253`, `1254`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1253 : outerTest entries1252 entries1253 entries1254 = true := by
  cega

/-- The test of the row `1254` passes on the stored numbers of the rows `1253`, `1254`, `1255`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1254 : outerTest entries1253 entries1254 entries1255 = true := by
  cega

/-- The test of the row `1255` passes on the stored numbers of the rows `1254`, `1255`, `1256`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1255 : outerTest entries1254 entries1255 entries1256 = true := by
  cega

/-- The test `rowTest j` passes for `1248 ≤ j ≤ 1255`. -/
theorem tests156_spec (j : ℕ) (ha : 1248 ≤ j) (hb : j ≤ 1255) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1247_eq
      entries1248_eq entries1249_eq test1248
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1248_eq
      entries1249_eq entries1250_eq test1249
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1249_eq
      entries1250_eq entries1251_eq test1250
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1250_eq
      entries1251_eq entries1252_eq test1251
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1251_eq
      entries1252_eq entries1253_eq test1252
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1252_eq
      entries1253_eq entries1254_eq test1253
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1253_eq
      entries1254_eq entries1255_eq test1254
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1254_eq
      entries1255_eq entries1256_eq test1255

end NavierStokes.Nonuniqueness.Exact.November.Strain
