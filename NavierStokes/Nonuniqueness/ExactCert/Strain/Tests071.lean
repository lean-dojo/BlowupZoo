/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests063

/-!
# The rows 568 to 575 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `568` to `575` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0568` to `test0575` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests071_spec` (one example): `rowTest j` passes for the rows `568` to `575`.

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

/-- The test of the row `568` passes on the stored numbers of the rows `567`, `568`, `569`:
the guard and the second differences. -/
theorem test0568 : innerTest entries0567 entries0568 entries0569 = true := by
  cega

/-- The test of the row `569` passes on the stored numbers of the rows `568`, `569`, `570`:
the guard and the second differences. -/
theorem test0569 : innerTest entries0568 entries0569 entries0570 = true := by
  cega

/-- The test of the row `570` passes on the stored numbers of the rows `569`, `570`, `571`:
the guard and the second differences. -/
theorem test0570 : innerTest entries0569 entries0570 entries0571 = true := by
  cega

/-- The test of the row `571` passes on the stored numbers of the rows `570`, `571`, `572`:
the guard and the second differences. -/
theorem test0571 : innerTest entries0570 entries0571 entries0572 = true := by
  cega

/-- The test of the row `572` passes on the stored numbers of the rows `571`, `572`, `573`:
the guard and the second differences. -/
theorem test0572 : innerTest entries0571 entries0572 entries0573 = true := by
  cega

/-- The test of the row `573` passes on the stored numbers of the rows `572`, `573`, `574`:
the guard and the second differences. -/
theorem test0573 : innerTest entries0572 entries0573 entries0574 = true := by
  cega

/-- The test of the row `574` passes on the stored numbers of the rows `573`, `574`, `575`:
the guard and the second differences. -/
theorem test0574 : innerTest entries0573 entries0574 entries0575 = true := by
  cega

/-- The test of the row `575` passes on the stored numbers of the rows `574`, `575`, `576`:
the guard and the second differences. -/
theorem test0575 : innerTest entries0574 entries0575 entries0576 = true := by
  cega

/-- The test `rowTest j` passes for `568 ≤ j ≤ 575`. -/
theorem tests071_spec (j : ℕ) (ha : 568 ≤ j) (hb : j ≤ 575) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0567_eq
      entries0568_eq entries0569_eq test0568
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0568_eq
      entries0569_eq entries0570_eq test0569
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0569_eq
      entries0570_eq entries0571_eq test0570
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0570_eq
      entries0571_eq entries0572_eq test0571
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0571_eq
      entries0572_eq entries0573_eq test0572
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0572_eq
      entries0573_eq entries0574_eq test0573
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0573_eq
      entries0574_eq entries0575_eq test0574
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0574_eq
      entries0575_eq entries0576_eq test0575

end NavierStokes.Nonuniqueness.Exact.November.Strain
