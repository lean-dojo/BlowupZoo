/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests038

/-!
# The rows 368 to 375 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `368` to `375` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0368` to `test0375` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests046_spec` (one example): `rowTest j` passes for the rows `368` to `375`.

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

/-- The test of the row `368` passes on the stored numbers of the rows `367`, `368`, `369`:
the guard and the second differences. -/
theorem test0368 : innerTest entries0367 entries0368 entries0369 = true := by
  cega

/-- The test of the row `369` passes on the stored numbers of the rows `368`, `369`, `370`:
the guard and the second differences. -/
theorem test0369 : innerTest entries0368 entries0369 entries0370 = true := by
  cega

/-- The test of the row `370` passes on the stored numbers of the rows `369`, `370`, `371`:
the guard and the second differences. -/
theorem test0370 : innerTest entries0369 entries0370 entries0371 = true := by
  cega

/-- The test of the row `371` passes on the stored numbers of the rows `370`, `371`, `372`:
the guard and the second differences. -/
theorem test0371 : innerTest entries0370 entries0371 entries0372 = true := by
  cega

/-- The test of the row `372` passes on the stored numbers of the rows `371`, `372`, `373`:
the guard and the second differences. -/
theorem test0372 : innerTest entries0371 entries0372 entries0373 = true := by
  cega

/-- The test of the row `373` passes on the stored numbers of the rows `372`, `373`, `374`:
the guard and the second differences. -/
theorem test0373 : innerTest entries0372 entries0373 entries0374 = true := by
  cega

/-- The test of the row `374` passes on the stored numbers of the rows `373`, `374`, `375`:
the guard and the second differences. -/
theorem test0374 : innerTest entries0373 entries0374 entries0375 = true := by
  cega

/-- The test of the row `375` passes on the stored numbers of the rows `374`, `375`, `376`:
the guard and the second differences. -/
theorem test0375 : innerTest entries0374 entries0375 entries0376 = true := by
  cega

/-- The test `rowTest j` passes for `368 ≤ j ≤ 375`. -/
theorem tests046_spec (j : ℕ) (ha : 368 ≤ j) (hb : j ≤ 375) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0367_eq
      entries0368_eq entries0369_eq test0368
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0368_eq
      entries0369_eq entries0370_eq test0369
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0369_eq
      entries0370_eq entries0371_eq test0370
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0370_eq
      entries0371_eq entries0372_eq test0371
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0371_eq
      entries0372_eq entries0373_eq test0372
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0372_eq
      entries0373_eq entries0374_eq test0373
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0373_eq
      entries0374_eq entries0375_eq test0374
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0374_eq
      entries0375_eq entries0376_eq test0375

end NavierStokes.Nonuniqueness.Exact.November.Strain
