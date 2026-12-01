/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests031

/-!
# The rows 312 to 319 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `312` to `319` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0312` to `test0319` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests039_spec` (one example): `rowTest j` passes for the rows `312` to `319`.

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

/-- The test of the row `312` passes on the stored numbers of the rows `311`, `312`, `313`:
the guard and the second differences. -/
theorem test0312 : innerTest entries0311 entries0312 entries0313 = true := by
  cega

/-- The test of the row `313` passes on the stored numbers of the rows `312`, `313`, `314`:
the guard and the second differences. -/
theorem test0313 : innerTest entries0312 entries0313 entries0314 = true := by
  cega

/-- The test of the row `314` passes on the stored numbers of the rows `313`, `314`, `315`:
the guard and the second differences. -/
theorem test0314 : innerTest entries0313 entries0314 entries0315 = true := by
  cega

/-- The test of the row `315` passes on the stored numbers of the rows `314`, `315`, `316`:
the guard and the second differences. -/
theorem test0315 : innerTest entries0314 entries0315 entries0316 = true := by
  cega

/-- The test of the row `316` passes on the stored numbers of the rows `315`, `316`, `317`:
the guard and the second differences. -/
theorem test0316 : innerTest entries0315 entries0316 entries0317 = true := by
  cega

/-- The test of the row `317` passes on the stored numbers of the rows `316`, `317`, `318`:
the guard and the second differences. -/
theorem test0317 : innerTest entries0316 entries0317 entries0318 = true := by
  cega

/-- The test of the row `318` passes on the stored numbers of the rows `317`, `318`, `319`:
the guard and the second differences. -/
theorem test0318 : innerTest entries0317 entries0318 entries0319 = true := by
  cega

/-- The test of the row `319` passes on the stored numbers of the rows `318`, `319`, `320`:
the guard and the second differences. -/
theorem test0319 : innerTest entries0318 entries0319 entries0320 = true := by
  cega

/-- The test `rowTest j` passes for `312 ≤ j ≤ 319`. -/
theorem tests039_spec (j : ℕ) (ha : 312 ≤ j) (hb : j ≤ 319) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0311_eq
      entries0312_eq entries0313_eq test0312
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0312_eq
      entries0313_eq entries0314_eq test0313
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0313_eq
      entries0314_eq entries0315_eq test0314
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0314_eq
      entries0315_eq entries0316_eq test0315
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0315_eq
      entries0316_eq entries0317_eq test0316
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0316_eq
      entries0317_eq entries0318_eq test0317
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0317_eq
      entries0318_eq entries0319_eq test0318
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0318_eq
      entries0319_eq entries0320_eq test0319

end NavierStokes.Nonuniqueness.Exact.November.Strain
