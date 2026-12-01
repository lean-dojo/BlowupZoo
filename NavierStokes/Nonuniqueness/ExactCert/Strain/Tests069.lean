/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests061

/-!
# The rows 552 to 559 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `552` to `559` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0552` to `test0559` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests069_spec` (one example): `rowTest j` passes for the rows `552` to `559`.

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

/-- The test of the row `552` passes on the stored numbers of the rows `551`, `552`, `553`:
the guard and the second differences. -/
theorem test0552 : innerTest entries0551 entries0552 entries0553 = true := by
  cega

/-- The test of the row `553` passes on the stored numbers of the rows `552`, `553`, `554`:
the guard and the second differences. -/
theorem test0553 : innerTest entries0552 entries0553 entries0554 = true := by
  cega

/-- The test of the row `554` passes on the stored numbers of the rows `553`, `554`, `555`:
the guard and the second differences. -/
theorem test0554 : innerTest entries0553 entries0554 entries0555 = true := by
  cega

/-- The test of the row `555` passes on the stored numbers of the rows `554`, `555`, `556`:
the guard and the second differences. -/
theorem test0555 : innerTest entries0554 entries0555 entries0556 = true := by
  cega

/-- The test of the row `556` passes on the stored numbers of the rows `555`, `556`, `557`:
the guard and the second differences. -/
theorem test0556 : innerTest entries0555 entries0556 entries0557 = true := by
  cega

/-- The test of the row `557` passes on the stored numbers of the rows `556`, `557`, `558`:
the guard and the second differences. -/
theorem test0557 : innerTest entries0556 entries0557 entries0558 = true := by
  cega

/-- The test of the row `558` passes on the stored numbers of the rows `557`, `558`, `559`:
the guard and the second differences. -/
theorem test0558 : innerTest entries0557 entries0558 entries0559 = true := by
  cega

/-- The test of the row `559` passes on the stored numbers of the rows `558`, `559`, `560`:
the guard and the second differences. -/
theorem test0559 : innerTest entries0558 entries0559 entries0560 = true := by
  cega

/-- The test `rowTest j` passes for `552 ≤ j ≤ 559`. -/
theorem tests069_spec (j : ℕ) (ha : 552 ≤ j) (hb : j ≤ 559) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0551_eq
      entries0552_eq entries0553_eq test0552
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0552_eq
      entries0553_eq entries0554_eq test0553
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0553_eq
      entries0554_eq entries0555_eq test0554
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0554_eq
      entries0555_eq entries0556_eq test0555
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0555_eq
      entries0556_eq entries0557_eq test0556
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0556_eq
      entries0557_eq entries0558_eq test0557
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0557_eq
      entries0558_eq entries0559_eq test0558
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0558_eq
      entries0559_eq entries0560_eq test0559

end NavierStokes.Nonuniqueness.Exact.November.Strain
