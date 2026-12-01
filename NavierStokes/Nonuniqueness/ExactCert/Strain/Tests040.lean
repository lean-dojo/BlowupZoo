/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests032

/-!
# The rows 320 to 327 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `320` to `327` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0320` to `test0327` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests040_spec` (one example): `rowTest j` passes for the rows `320` to `327`.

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

/-- The test of the row `320` passes on the stored numbers of the rows `319`, `320`, `321`:
the guard and the second differences. -/
theorem test0320 : innerTest entries0319 entries0320 entries0321 = true := by
  cega

/-- The test of the row `321` passes on the stored numbers of the rows `320`, `321`, `322`:
the guard and the second differences. -/
theorem test0321 : innerTest entries0320 entries0321 entries0322 = true := by
  cega

/-- The test of the row `322` passes on the stored numbers of the rows `321`, `322`, `323`:
the guard and the second differences. -/
theorem test0322 : innerTest entries0321 entries0322 entries0323 = true := by
  cega

/-- The test of the row `323` passes on the stored numbers of the rows `322`, `323`, `324`:
the guard and the second differences. -/
theorem test0323 : innerTest entries0322 entries0323 entries0324 = true := by
  cega

/-- The test of the row `324` passes on the stored numbers of the rows `323`, `324`, `325`:
the guard and the second differences. -/
theorem test0324 : innerTest entries0323 entries0324 entries0325 = true := by
  cega

/-- The test of the row `325` passes on the stored numbers of the rows `324`, `325`, `326`:
the guard and the second differences. -/
theorem test0325 : innerTest entries0324 entries0325 entries0326 = true := by
  cega

/-- The test of the row `326` passes on the stored numbers of the rows `325`, `326`, `327`:
the guard and the second differences. -/
theorem test0326 : innerTest entries0325 entries0326 entries0327 = true := by
  cega

/-- The test of the row `327` passes on the stored numbers of the rows `326`, `327`, `328`:
the guard and the second differences. -/
theorem test0327 : innerTest entries0326 entries0327 entries0328 = true := by
  cega

/-- The test `rowTest j` passes for `320 ≤ j ≤ 327`. -/
theorem tests040_spec (j : ℕ) (ha : 320 ≤ j) (hb : j ≤ 327) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0319_eq
      entries0320_eq entries0321_eq test0320
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0320_eq
      entries0321_eq entries0322_eq test0321
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0321_eq
      entries0322_eq entries0323_eq test0322
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0322_eq
      entries0323_eq entries0324_eq test0323
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0323_eq
      entries0324_eq entries0325_eq test0324
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0324_eq
      entries0325_eq entries0326_eq test0325
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0325_eq
      entries0326_eq entries0327_eq test0326
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0326_eq
      entries0327_eq entries0328_eq test0327

end NavierStokes.Nonuniqueness.Exact.November.Strain
