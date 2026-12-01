/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests142

/-!
# The rows 1200 to 1207 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1200` to `1207` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1200` to `test1207` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests150_spec` (one example): `rowTest j` passes for the rows `1200` to `1207`.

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

/-- The test of the row `1200` passes on the stored numbers of the rows `1199`, `1200`, `1201`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1200 : outerTest entries1199 entries1200 entries1201 = true := by
  cega

/-- The test of the row `1201` passes on the stored numbers of the rows `1200`, `1201`, `1202`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1201 : outerTest entries1200 entries1201 entries1202 = true := by
  cega

/-- The test of the row `1202` passes on the stored numbers of the rows `1201`, `1202`, `1203`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1202 : outerTest entries1201 entries1202 entries1203 = true := by
  cega

/-- The test of the row `1203` passes on the stored numbers of the rows `1202`, `1203`, `1204`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1203 : outerTest entries1202 entries1203 entries1204 = true := by
  cega

/-- The test of the row `1204` passes on the stored numbers of the rows `1203`, `1204`, `1205`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1204 : outerTest entries1203 entries1204 entries1205 = true := by
  cega

/-- The test of the row `1205` passes on the stored numbers of the rows `1204`, `1205`, `1206`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1205 : outerTest entries1204 entries1205 entries1206 = true := by
  cega

/-- The test of the row `1206` passes on the stored numbers of the rows `1205`, `1206`, `1207`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1206 : outerTest entries1205 entries1206 entries1207 = true := by
  cega

/-- The test of the row `1207` passes on the stored numbers of the rows `1206`, `1207`, `1208`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1207 : outerTest entries1206 entries1207 entries1208 = true := by
  cega

/-- The test `rowTest j` passes for `1200 ≤ j ≤ 1207`. -/
theorem tests150_spec (j : ℕ) (ha : 1200 ≤ j) (hb : j ≤ 1207) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1199_eq
      entries1200_eq entries1201_eq test1200
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1200_eq
      entries1201_eq entries1202_eq test1201
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1201_eq
      entries1202_eq entries1203_eq test1202
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1202_eq
      entries1203_eq entries1204_eq test1203
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1203_eq
      entries1204_eq entries1205_eq test1204
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1204_eq
      entries1205_eq entries1206_eq test1205
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1205_eq
      entries1206_eq entries1207_eq test1206
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1206_eq
      entries1207_eq entries1208_eq test1207

end NavierStokes.Nonuniqueness.Exact.November.Strain
