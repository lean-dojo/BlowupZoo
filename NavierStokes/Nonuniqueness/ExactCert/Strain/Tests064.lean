/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests056

/-!
# The rows 512 to 519 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `512` to `519` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0512` to `test0519` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests064_spec` (one example): `rowTest j` passes for the rows `512` to `519`.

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

/-- The test of the row `512` passes on the stored numbers of the rows `511`, `512`, `513`:
the guard and the second differences. -/
theorem test0512 : innerTest entries0511 entries0512 entries0513 = true := by
  cega

/-- The test of the row `513` passes on the stored numbers of the rows `512`, `513`, `514`:
the guard and the second differences. -/
theorem test0513 : innerTest entries0512 entries0513 entries0514 = true := by
  cega

/-- The test of the row `514` passes on the stored numbers of the rows `513`, `514`, `515`:
the guard and the second differences. -/
theorem test0514 : innerTest entries0513 entries0514 entries0515 = true := by
  cega

/-- The test of the row `515` passes on the stored numbers of the rows `514`, `515`, `516`:
the guard and the second differences. -/
theorem test0515 : innerTest entries0514 entries0515 entries0516 = true := by
  cega

/-- The test of the row `516` passes on the stored numbers of the rows `515`, `516`, `517`:
the guard and the second differences. -/
theorem test0516 : innerTest entries0515 entries0516 entries0517 = true := by
  cega

/-- The test of the row `517` passes on the stored numbers of the rows `516`, `517`, `518`:
the guard and the second differences. -/
theorem test0517 : innerTest entries0516 entries0517 entries0518 = true := by
  cega

/-- The test of the row `518` passes on the stored numbers of the rows `517`, `518`, `519`:
the guard and the second differences. -/
theorem test0518 : innerTest entries0517 entries0518 entries0519 = true := by
  cega

/-- The test of the row `519` passes on the stored numbers of the rows `518`, `519`, `520`:
the guard and the second differences. -/
theorem test0519 : innerTest entries0518 entries0519 entries0520 = true := by
  cega

/-- The test `rowTest j` passes for `512 ≤ j ≤ 519`. -/
theorem tests064_spec (j : ℕ) (ha : 512 ≤ j) (hb : j ≤ 519) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0511_eq
      entries0512_eq entries0513_eq test0512
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0512_eq
      entries0513_eq entries0514_eq test0513
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0513_eq
      entries0514_eq entries0515_eq test0514
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0514_eq
      entries0515_eq entries0516_eq test0515
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0515_eq
      entries0516_eq entries0517_eq test0516
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0516_eq
      entries0517_eq entries0518_eq test0517
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0517_eq
      entries0518_eq entries0519_eq test0518
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0518_eq
      entries0519_eq entries0520_eq test0519

end NavierStokes.Nonuniqueness.Exact.November.Strain
