/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests053

/-!
# The rows 488 to 495 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `488` to `495` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0488` to `test0495` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests061_spec` (one example): `rowTest j` passes for the rows `488` to `495`.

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

/-- The test of the row `488` passes on the stored numbers of the rows `487`, `488`, `489`:
the guard and the second differences. -/
theorem test0488 : innerTest entries0487 entries0488 entries0489 = true := by
  cega

/-- The test of the row `489` passes on the stored numbers of the rows `488`, `489`, `490`:
the guard and the second differences. -/
theorem test0489 : innerTest entries0488 entries0489 entries0490 = true := by
  cega

/-- The test of the row `490` passes on the stored numbers of the rows `489`, `490`, `491`:
the guard and the second differences. -/
theorem test0490 : innerTest entries0489 entries0490 entries0491 = true := by
  cega

/-- The test of the row `491` passes on the stored numbers of the rows `490`, `491`, `492`:
the guard and the second differences. -/
theorem test0491 : innerTest entries0490 entries0491 entries0492 = true := by
  cega

/-- The test of the row `492` passes on the stored numbers of the rows `491`, `492`, `493`:
the guard and the second differences. -/
theorem test0492 : innerTest entries0491 entries0492 entries0493 = true := by
  cega

/-- The test of the row `493` passes on the stored numbers of the rows `492`, `493`, `494`:
the guard and the second differences. -/
theorem test0493 : innerTest entries0492 entries0493 entries0494 = true := by
  cega

/-- The test of the row `494` passes on the stored numbers of the rows `493`, `494`, `495`:
the guard and the second differences. -/
theorem test0494 : innerTest entries0493 entries0494 entries0495 = true := by
  cega

/-- The test of the row `495` passes on the stored numbers of the rows `494`, `495`, `496`:
the guard and the second differences. -/
theorem test0495 : innerTest entries0494 entries0495 entries0496 = true := by
  cega

/-- The test `rowTest j` passes for `488 ≤ j ≤ 495`. -/
theorem tests061_spec (j : ℕ) (ha : 488 ≤ j) (hb : j ≤ 495) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0487_eq
      entries0488_eq entries0489_eq test0488
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0488_eq
      entries0489_eq entries0490_eq test0489
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0489_eq
      entries0490_eq entries0491_eq test0490
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0490_eq
      entries0491_eq entries0492_eq test0491
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0491_eq
      entries0492_eq entries0493_eq test0492
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0492_eq
      entries0493_eq entries0494_eq test0493
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0493_eq
      entries0494_eq entries0495_eq test0494
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0494_eq
      entries0495_eq entries0496_eq test0495

end NavierStokes.Nonuniqueness.Exact.November.Strain
