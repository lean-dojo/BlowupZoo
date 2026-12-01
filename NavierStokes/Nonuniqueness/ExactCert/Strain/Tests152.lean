/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests144

/-!
# The rows 1216 to 1223 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1216` to `1223` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1216` to `test1223` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests152_spec` (one example): `rowTest j` passes for the rows `1216` to `1223`.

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

/-- The test of the row `1216` passes on the stored numbers of the rows `1215`, `1216`, `1217`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1216 : outerTest entries1215 entries1216 entries1217 = true := by
  cega

/-- The test of the row `1217` passes on the stored numbers of the rows `1216`, `1217`, `1218`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1217 : outerTest entries1216 entries1217 entries1218 = true := by
  cega

/-- The test of the row `1218` passes on the stored numbers of the rows `1217`, `1218`, `1219`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1218 : outerTest entries1217 entries1218 entries1219 = true := by
  cega

/-- The test of the row `1219` passes on the stored numbers of the rows `1218`, `1219`, `1220`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1219 : outerTest entries1218 entries1219 entries1220 = true := by
  cega

/-- The test of the row `1220` passes on the stored numbers of the rows `1219`, `1220`, `1221`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1220 : outerTest entries1219 entries1220 entries1221 = true := by
  cega

/-- The test of the row `1221` passes on the stored numbers of the rows `1220`, `1221`, `1222`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1221 : outerTest entries1220 entries1221 entries1222 = true := by
  cega

/-- The test of the row `1222` passes on the stored numbers of the rows `1221`, `1222`, `1223`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1222 : outerTest entries1221 entries1222 entries1223 = true := by
  cega

/-- The test of the row `1223` passes on the stored numbers of the rows `1222`, `1223`, `1224`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1223 : outerTest entries1222 entries1223 entries1224 = true := by
  cega

/-- The test `rowTest j` passes for `1216 ≤ j ≤ 1223`. -/
theorem tests152_spec (j : ℕ) (ha : 1216 ≤ j) (hb : j ≤ 1223) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1215_eq
      entries1216_eq entries1217_eq test1216
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1216_eq
      entries1217_eq entries1218_eq test1217
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1217_eq
      entries1218_eq entries1219_eq test1218
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1218_eq
      entries1219_eq entries1220_eq test1219
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1219_eq
      entries1220_eq entries1221_eq test1220
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1220_eq
      entries1221_eq entries1222_eq test1221
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1221_eq
      entries1222_eq entries1223_eq test1222
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1222_eq
      entries1223_eq entries1224_eq test1223

end NavierStokes.Nonuniqueness.Exact.November.Strain
