/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests141

/-!
# The rows 1192 to 1199 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1192` to `1199` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1192` to `test1199` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests149_spec` (one example): `rowTest j` passes for the rows `1192` to `1199`.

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

/-- The test of the row `1192` passes on the stored numbers of the rows `1191`, `1192`, `1193`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1192 : outerTest entries1191 entries1192 entries1193 = true := by
  cega

/-- The test of the row `1193` passes on the stored numbers of the rows `1192`, `1193`, `1194`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1193 : outerTest entries1192 entries1193 entries1194 = true := by
  cega

/-- The test of the row `1194` passes on the stored numbers of the rows `1193`, `1194`, `1195`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1194 : outerTest entries1193 entries1194 entries1195 = true := by
  cega

/-- The test of the row `1195` passes on the stored numbers of the rows `1194`, `1195`, `1196`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1195 : outerTest entries1194 entries1195 entries1196 = true := by
  cega

/-- The test of the row `1196` passes on the stored numbers of the rows `1195`, `1196`, `1197`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1196 : outerTest entries1195 entries1196 entries1197 = true := by
  cega

/-- The test of the row `1197` passes on the stored numbers of the rows `1196`, `1197`, `1198`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1197 : outerTest entries1196 entries1197 entries1198 = true := by
  cega

/-- The test of the row `1198` passes on the stored numbers of the rows `1197`, `1198`, `1199`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1198 : outerTest entries1197 entries1198 entries1199 = true := by
  cega

/-- The test of the row `1199` passes on the stored numbers of the rows `1198`, `1199`, `1200`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1199 : outerTest entries1198 entries1199 entries1200 = true := by
  cega

/-- The test `rowTest j` passes for `1192 ≤ j ≤ 1199`. -/
theorem tests149_spec (j : ℕ) (ha : 1192 ≤ j) (hb : j ≤ 1199) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1191_eq
      entries1192_eq entries1193_eq test1192
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1192_eq
      entries1193_eq entries1194_eq test1193
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1193_eq
      entries1194_eq entries1195_eq test1194
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1194_eq
      entries1195_eq entries1196_eq test1195
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1195_eq
      entries1196_eq entries1197_eq test1196
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1196_eq
      entries1197_eq entries1198_eq test1197
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1197_eq
      entries1198_eq entries1199_eq test1198
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1198_eq
      entries1199_eq entries1200_eq test1199

end NavierStokes.Nonuniqueness.Exact.November.Strain
