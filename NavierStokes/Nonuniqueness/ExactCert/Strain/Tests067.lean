/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests059

/-!
# The rows 536 to 543 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `536` to `543` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0536` to `test0543` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests067_spec` (one example): `rowTest j` passes for the rows `536` to `543`.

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

/-- The test of the row `536` passes on the stored numbers of the rows `535`, `536`, `537`:
the guard and the second differences. -/
theorem test0536 : innerTest entries0535 entries0536 entries0537 = true := by
  cega

/-- The test of the row `537` passes on the stored numbers of the rows `536`, `537`, `538`:
the guard and the second differences. -/
theorem test0537 : innerTest entries0536 entries0537 entries0538 = true := by
  cega

/-- The test of the row `538` passes on the stored numbers of the rows `537`, `538`, `539`:
the guard and the second differences. -/
theorem test0538 : innerTest entries0537 entries0538 entries0539 = true := by
  cega

/-- The test of the row `539` passes on the stored numbers of the rows `538`, `539`, `540`:
the guard and the second differences. -/
theorem test0539 : innerTest entries0538 entries0539 entries0540 = true := by
  cega

/-- The test of the row `540` passes on the stored numbers of the rows `539`, `540`, `541`:
the guard and the second differences. -/
theorem test0540 : innerTest entries0539 entries0540 entries0541 = true := by
  cega

/-- The test of the row `541` passes on the stored numbers of the rows `540`, `541`, `542`:
the guard and the second differences. -/
theorem test0541 : innerTest entries0540 entries0541 entries0542 = true := by
  cega

/-- The test of the row `542` passes on the stored numbers of the rows `541`, `542`, `543`:
the guard and the second differences. -/
theorem test0542 : innerTest entries0541 entries0542 entries0543 = true := by
  cega

/-- The test of the row `543` passes on the stored numbers of the rows `542`, `543`, `544`:
the guard and the second differences. -/
theorem test0543 : innerTest entries0542 entries0543 entries0544 = true := by
  cega

/-- The test `rowTest j` passes for `536 ≤ j ≤ 543`. -/
theorem tests067_spec (j : ℕ) (ha : 536 ≤ j) (hb : j ≤ 543) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0535_eq
      entries0536_eq entries0537_eq test0536
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0536_eq
      entries0537_eq entries0538_eq test0537
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0537_eq
      entries0538_eq entries0539_eq test0538
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0538_eq
      entries0539_eq entries0540_eq test0539
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0539_eq
      entries0540_eq entries0541_eq test0540
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0540_eq
      entries0541_eq entries0542_eq test0541
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0541_eq
      entries0542_eq entries0543_eq test0542
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0542_eq
      entries0543_eq entries0544_eq test0543

end NavierStokes.Nonuniqueness.Exact.November.Strain
