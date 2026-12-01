/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests066

/-!
# The rows 592 to 599 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `592` to `599` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0592` to `test0599` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests074_spec` (one example): `rowTest j` passes for the rows `592` to `599`.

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

/-- The test of the row `592` passes on the stored numbers of the rows `591`, `592`, `593`:
the guard and the second differences. -/
theorem test0592 : innerTest entries0591 entries0592 entries0593 = true := by
  cega

/-- The test of the row `593` passes on the stored numbers of the rows `592`, `593`, `594`:
the guard and the second differences. -/
theorem test0593 : innerTest entries0592 entries0593 entries0594 = true := by
  cega

/-- The test of the row `594` passes on the stored numbers of the rows `593`, `594`, `595`:
the guard and the second differences. -/
theorem test0594 : innerTest entries0593 entries0594 entries0595 = true := by
  cega

/-- The test of the row `595` passes on the stored numbers of the rows `594`, `595`, `596`:
the guard and the second differences. -/
theorem test0595 : innerTest entries0594 entries0595 entries0596 = true := by
  cega

/-- The test of the row `596` passes on the stored numbers of the rows `595`, `596`, `597`:
the guard and the second differences. -/
theorem test0596 : innerTest entries0595 entries0596 entries0597 = true := by
  cega

/-- The test of the row `597` passes on the stored numbers of the rows `596`, `597`, `598`:
the guard and the second differences. -/
theorem test0597 : innerTest entries0596 entries0597 entries0598 = true := by
  cega

/-- The test of the row `598` passes on the stored numbers of the rows `597`, `598`, `599`:
the guard and the second differences. -/
theorem test0598 : innerTest entries0597 entries0598 entries0599 = true := by
  cega

/-- The test of the row `599` passes on the stored numbers of the rows `598`, `599`, `600`:
the guard and the second differences. -/
theorem test0599 : innerTest entries0598 entries0599 entries0600 = true := by
  cega

/-- The test `rowTest j` passes for `592 ≤ j ≤ 599`. -/
theorem tests074_spec (j : ℕ) (ha : 592 ≤ j) (hb : j ≤ 599) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0591_eq
      entries0592_eq entries0593_eq test0592
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0592_eq
      entries0593_eq entries0594_eq test0593
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0593_eq
      entries0594_eq entries0595_eq test0594
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0594_eq
      entries0595_eq entries0596_eq test0595
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0595_eq
      entries0596_eq entries0597_eq test0596
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0596_eq
      entries0597_eq entries0598_eq test0597
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0597_eq
      entries0598_eq entries0599_eq test0598
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0598_eq
      entries0599_eq entries0600_eq test0599

end NavierStokes.Nonuniqueness.Exact.November.Strain
