/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests030

/-!
# The rows 304 to 311 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `304` to `311` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0304` to `test0311` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests038_spec` (one example): `rowTest j` passes for the rows `304` to `311`.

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

/-- The test of the row `304` passes on the stored numbers of the rows `303`, `304`, `305`:
the guard and the second differences. -/
theorem test0304 : innerTest entries0303 entries0304 entries0305 = true := by
  cega

/-- The test of the row `305` passes on the stored numbers of the rows `304`, `305`, `306`:
the guard and the second differences. -/
theorem test0305 : innerTest entries0304 entries0305 entries0306 = true := by
  cega

/-- The test of the row `306` passes on the stored numbers of the rows `305`, `306`, `307`:
the guard and the second differences. -/
theorem test0306 : innerTest entries0305 entries0306 entries0307 = true := by
  cega

/-- The test of the row `307` passes on the stored numbers of the rows `306`, `307`, `308`:
the guard and the second differences. -/
theorem test0307 : innerTest entries0306 entries0307 entries0308 = true := by
  cega

/-- The test of the row `308` passes on the stored numbers of the rows `307`, `308`, `309`:
the guard and the second differences. -/
theorem test0308 : innerTest entries0307 entries0308 entries0309 = true := by
  cega

/-- The test of the row `309` passes on the stored numbers of the rows `308`, `309`, `310`:
the guard and the second differences. -/
theorem test0309 : innerTest entries0308 entries0309 entries0310 = true := by
  cega

/-- The test of the row `310` passes on the stored numbers of the rows `309`, `310`, `311`:
the guard and the second differences. -/
theorem test0310 : innerTest entries0309 entries0310 entries0311 = true := by
  cega

/-- The test of the row `311` passes on the stored numbers of the rows `310`, `311`, `312`:
the guard and the second differences. -/
theorem test0311 : innerTest entries0310 entries0311 entries0312 = true := by
  cega

/-- The test `rowTest j` passes for `304 ≤ j ≤ 311`. -/
theorem tests038_spec (j : ℕ) (ha : 304 ≤ j) (hb : j ≤ 311) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0303_eq
      entries0304_eq entries0305_eq test0304
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0304_eq
      entries0305_eq entries0306_eq test0305
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0305_eq
      entries0306_eq entries0307_eq test0306
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0306_eq
      entries0307_eq entries0308_eq test0307
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0307_eq
      entries0308_eq entries0309_eq test0308
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0308_eq
      entries0309_eq entries0310_eq test0309
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0309_eq
      entries0310_eq entries0311_eq test0310
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0310_eq
      entries0311_eq entries0312_eq test0311

end NavierStokes.Nonuniqueness.Exact.November.Strain
