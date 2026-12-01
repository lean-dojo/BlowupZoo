/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests057

/-!
# The rows 520 to 527 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `520` to `527` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0520` to `test0527` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests065_spec` (one example): `rowTest j` passes for the rows `520` to `527`.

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

/-- The test of the row `520` passes on the stored numbers of the rows `519`, `520`, `521`:
the guard and the second differences. -/
theorem test0520 : innerTest entries0519 entries0520 entries0521 = true := by
  cega

/-- The test of the row `521` passes on the stored numbers of the rows `520`, `521`, `522`:
the guard and the second differences. -/
theorem test0521 : innerTest entries0520 entries0521 entries0522 = true := by
  cega

/-- The test of the row `522` passes on the stored numbers of the rows `521`, `522`, `523`:
the guard and the second differences. -/
theorem test0522 : innerTest entries0521 entries0522 entries0523 = true := by
  cega

/-- The test of the row `523` passes on the stored numbers of the rows `522`, `523`, `524`:
the guard and the second differences. -/
theorem test0523 : innerTest entries0522 entries0523 entries0524 = true := by
  cega

/-- The test of the row `524` passes on the stored numbers of the rows `523`, `524`, `525`:
the guard and the second differences. -/
theorem test0524 : innerTest entries0523 entries0524 entries0525 = true := by
  cega

/-- The test of the row `525` passes on the stored numbers of the rows `524`, `525`, `526`:
the guard and the second differences. -/
theorem test0525 : innerTest entries0524 entries0525 entries0526 = true := by
  cega

/-- The test of the row `526` passes on the stored numbers of the rows `525`, `526`, `527`:
the guard and the second differences. -/
theorem test0526 : innerTest entries0525 entries0526 entries0527 = true := by
  cega

/-- The test of the row `527` passes on the stored numbers of the rows `526`, `527`, `528`:
the guard and the second differences. -/
theorem test0527 : innerTest entries0526 entries0527 entries0528 = true := by
  cega

/-- The test `rowTest j` passes for `520 ≤ j ≤ 527`. -/
theorem tests065_spec (j : ℕ) (ha : 520 ≤ j) (hb : j ≤ 527) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0519_eq
      entries0520_eq entries0521_eq test0520
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0520_eq
      entries0521_eq entries0522_eq test0521
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0521_eq
      entries0522_eq entries0523_eq test0522
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0522_eq
      entries0523_eq entries0524_eq test0523
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0523_eq
      entries0524_eq entries0525_eq test0524
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0524_eq
      entries0525_eq entries0526_eq test0525
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0525_eq
      entries0526_eq entries0527_eq test0526
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0526_eq
      entries0527_eq entries0528_eq test0527

end NavierStokes.Nonuniqueness.Exact.November.Strain
