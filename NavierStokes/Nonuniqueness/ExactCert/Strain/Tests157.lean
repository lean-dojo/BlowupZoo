/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests149

/-!
# The rows 1256 to 1263 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1256` to `1263` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1256` to `test1263` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests157_spec` (one example): `rowTest j` passes for the rows `1256` to `1263`.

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

/-- The test of the row `1256` passes on the stored numbers of the rows `1255`, `1256`, `1257`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1256 : outerTest entries1255 entries1256 entries1257 = true := by
  cega

/-- The test of the row `1257` passes on the stored numbers of the rows `1256`, `1257`, `1258`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1257 : outerTest entries1256 entries1257 entries1258 = true := by
  cega

/-- The test of the row `1258` passes on the stored numbers of the rows `1257`, `1258`, `1259`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1258 : outerTest entries1257 entries1258 entries1259 = true := by
  cega

/-- The test of the row `1259` passes on the stored numbers of the rows `1258`, `1259`, `1260`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1259 : outerTest entries1258 entries1259 entries1260 = true := by
  cega

/-- The test of the row `1260` passes on the stored numbers of the rows `1259`, `1260`, `1261`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1260 : outerTest entries1259 entries1260 entries1261 = true := by
  cega

/-- The test of the row `1261` passes on the stored numbers of the rows `1260`, `1261`, `1262`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1261 : outerTest entries1260 entries1261 entries1262 = true := by
  cega

/-- The test of the row `1262` passes on the stored numbers of the rows `1261`, `1262`, `1263`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1262 : outerTest entries1261 entries1262 entries1263 = true := by
  cega

/-- The test of the row `1263` passes on the stored numbers of the rows `1262`, `1263`, `1264`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1263 : outerTest entries1262 entries1263 entries1264 = true := by
  cega

/-- The test `rowTest j` passes for `1256 ≤ j ≤ 1263`. -/
theorem tests157_spec (j : ℕ) (ha : 1256 ≤ j) (hb : j ≤ 1263) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1255_eq
      entries1256_eq entries1257_eq test1256
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1256_eq
      entries1257_eq entries1258_eq test1257
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1257_eq
      entries1258_eq entries1259_eq test1258
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1258_eq
      entries1259_eq entries1260_eq test1259
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1259_eq
      entries1260_eq entries1261_eq test1260
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1260_eq
      entries1261_eq entries1262_eq test1261
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1261_eq
      entries1262_eq entries1263_eq test1262
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1262_eq
      entries1263_eq entries1264_eq test1263

end NavierStokes.Nonuniqueness.Exact.November.Strain
