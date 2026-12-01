/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests052

/-!
# The rows 480 to 487 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `480` to `487` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0480` to `test0487` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests060_spec` (one example): `rowTest j` passes for the rows `480` to `487`.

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

/-- The test of the row `480` passes on the stored numbers of the rows `479`, `480`, `481`:
the guard and the second differences. -/
theorem test0480 : innerTest entries0479 entries0480 entries0481 = true := by
  cega

/-- The test of the row `481` passes on the stored numbers of the rows `480`, `481`, `482`:
the guard and the second differences. -/
theorem test0481 : innerTest entries0480 entries0481 entries0482 = true := by
  cega

/-- The test of the row `482` passes on the stored numbers of the rows `481`, `482`, `483`:
the guard and the second differences. -/
theorem test0482 : innerTest entries0481 entries0482 entries0483 = true := by
  cega

/-- The test of the row `483` passes on the stored numbers of the rows `482`, `483`, `484`:
the guard and the second differences. -/
theorem test0483 : innerTest entries0482 entries0483 entries0484 = true := by
  cega

/-- The test of the row `484` passes on the stored numbers of the rows `483`, `484`, `485`:
the guard and the second differences. -/
theorem test0484 : innerTest entries0483 entries0484 entries0485 = true := by
  cega

/-- The test of the row `485` passes on the stored numbers of the rows `484`, `485`, `486`:
the guard and the second differences. -/
theorem test0485 : innerTest entries0484 entries0485 entries0486 = true := by
  cega

/-- The test of the row `486` passes on the stored numbers of the rows `485`, `486`, `487`:
the guard and the second differences. -/
theorem test0486 : innerTest entries0485 entries0486 entries0487 = true := by
  cega

/-- The test of the row `487` passes on the stored numbers of the rows `486`, `487`, `488`:
the guard and the second differences. -/
theorem test0487 : innerTest entries0486 entries0487 entries0488 = true := by
  cega

/-- The test `rowTest j` passes for `480 ≤ j ≤ 487`. -/
theorem tests060_spec (j : ℕ) (ha : 480 ≤ j) (hb : j ≤ 487) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0479_eq
      entries0480_eq entries0481_eq test0480
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0480_eq
      entries0481_eq entries0482_eq test0481
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0481_eq
      entries0482_eq entries0483_eq test0482
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0482_eq
      entries0483_eq entries0484_eq test0483
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0483_eq
      entries0484_eq entries0485_eq test0484
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0484_eq
      entries0485_eq entries0486_eq test0485
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0485_eq
      entries0486_eq entries0487_eq test0486
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0486_eq
      entries0487_eq entries0488_eq test0487

end NavierStokes.Nonuniqueness.Exact.November.Strain
