/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests069

/-!
# The rows 616 to 623 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `616` to `623` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0616` to `test0623` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests077_spec` (one example): `rowTest j` passes for the rows `616` to `623`.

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

/-- The test of the row `616` passes on the stored numbers of the rows `615`, `616`, `617`:
the guard and the second differences. -/
theorem test0616 : innerTest entries0615 entries0616 entries0617 = true := by
  cega

/-- The test of the row `617` passes on the stored numbers of the rows `616`, `617`, `618`:
the guard and the second differences. -/
theorem test0617 : innerTest entries0616 entries0617 entries0618 = true := by
  cega

/-- The test of the row `618` passes on the stored numbers of the rows `617`, `618`, `619`:
the guard and the second differences. -/
theorem test0618 : innerTest entries0617 entries0618 entries0619 = true := by
  cega

/-- The test of the row `619` passes on the stored numbers of the rows `618`, `619`, `620`:
the guard and the second differences. -/
theorem test0619 : innerTest entries0618 entries0619 entries0620 = true := by
  cega

/-- The test of the row `620` passes on the stored numbers of the rows `619`, `620`, `621`:
the guard and the second differences. -/
theorem test0620 : innerTest entries0619 entries0620 entries0621 = true := by
  cega

/-- The test of the row `621` passes on the stored numbers of the rows `620`, `621`, `622`:
the guard and the second differences. -/
theorem test0621 : innerTest entries0620 entries0621 entries0622 = true := by
  cega

/-- The test of the row `622` passes on the stored numbers of the rows `621`, `622`, `623`:
the guard and the second differences. -/
theorem test0622 : innerTest entries0621 entries0622 entries0623 = true := by
  cega

/-- The test of the row `623` passes on the stored numbers of the rows `622`, `623`, `624`:
the guard and the second differences. -/
theorem test0623 : innerTest entries0622 entries0623 entries0624 = true := by
  cega

/-- The test `rowTest j` passes for `616 ≤ j ≤ 623`. -/
theorem tests077_spec (j : ℕ) (ha : 616 ≤ j) (hb : j ≤ 623) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0615_eq
      entries0616_eq entries0617_eq test0616
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0616_eq
      entries0617_eq entries0618_eq test0617
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0617_eq
      entries0618_eq entries0619_eq test0618
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0618_eq
      entries0619_eq entries0620_eq test0619
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0619_eq
      entries0620_eq entries0621_eq test0620
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0620_eq
      entries0621_eq entries0622_eq test0621
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0621_eq
      entries0622_eq entries0623_eq test0622
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0622_eq
      entries0623_eq entries0624_eq test0623

end NavierStokes.Nonuniqueness.Exact.November.Strain
