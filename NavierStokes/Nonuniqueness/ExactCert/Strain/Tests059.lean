/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests051

/-!
# The rows 472 to 479 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `472` to `479` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0472` to `test0479` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests059_spec` (one example): `rowTest j` passes for the rows `472` to `479`.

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

/-- The test of the row `472` passes on the stored numbers of the rows `471`, `472`, `473`:
the guard and the second differences. -/
theorem test0472 : innerTest entries0471 entries0472 entries0473 = true := by
  cega

/-- The test of the row `473` passes on the stored numbers of the rows `472`, `473`, `474`:
the guard and the second differences. -/
theorem test0473 : innerTest entries0472 entries0473 entries0474 = true := by
  cega

/-- The test of the row `474` passes on the stored numbers of the rows `473`, `474`, `475`:
the guard and the second differences. -/
theorem test0474 : innerTest entries0473 entries0474 entries0475 = true := by
  cega

/-- The test of the row `475` passes on the stored numbers of the rows `474`, `475`, `476`:
the guard and the second differences. -/
theorem test0475 : innerTest entries0474 entries0475 entries0476 = true := by
  cega

/-- The test of the row `476` passes on the stored numbers of the rows `475`, `476`, `477`:
the guard and the second differences. -/
theorem test0476 : innerTest entries0475 entries0476 entries0477 = true := by
  cega

/-- The test of the row `477` passes on the stored numbers of the rows `476`, `477`, `478`:
the guard and the second differences. -/
theorem test0477 : innerTest entries0476 entries0477 entries0478 = true := by
  cega

/-- The test of the row `478` passes on the stored numbers of the rows `477`, `478`, `479`:
the guard and the second differences. -/
theorem test0478 : innerTest entries0477 entries0478 entries0479 = true := by
  cega

/-- The test of the row `479` passes on the stored numbers of the rows `478`, `479`, `480`:
the guard and the second differences. -/
theorem test0479 : innerTest entries0478 entries0479 entries0480 = true := by
  cega

/-- The test `rowTest j` passes for `472 ≤ j ≤ 479`. -/
theorem tests059_spec (j : ℕ) (ha : 472 ≤ j) (hb : j ≤ 479) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0471_eq
      entries0472_eq entries0473_eq test0472
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0472_eq
      entries0473_eq entries0474_eq test0473
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0473_eq
      entries0474_eq entries0475_eq test0474
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0474_eq
      entries0475_eq entries0476_eq test0475
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0475_eq
      entries0476_eq entries0477_eq test0476
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0476_eq
      entries0477_eq entries0478_eq test0477
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0477_eq
      entries0478_eq entries0479_eq test0478
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0478_eq
      entries0479_eq entries0480_eq test0479

end NavierStokes.Nonuniqueness.Exact.November.Strain
